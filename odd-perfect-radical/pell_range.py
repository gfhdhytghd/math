"""Run the mixed Pell interval checks with a bounded number of workers."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import argparse
import csv
import subprocess
import sys

BASE = Path(__file__).resolve().parent
HEAD = "band,first,last,center,three_exponent,bits,bound,status"
BANDS = (774, 842, 894, 938, 978, 1030, 1112)
RATES = ((44, 640), (57, 671), (68, 704), (78, 734), (91, 751), (112, 713), (12, 590))


def constants():
    # Lower and upper estimates for (2+sqrt(3))^k via 2*A_k - lambda^(-k).
    def unit(k):
        if not k:
            return 1, 0
        x, y = unit(k // 2)
        x, y = 2*x*x-1, 2*x*y
        return (2*x+3*y, x+2*y) if k % 2 else (x, y)

    assert (1 << 1584) < 3**1000 < (1 << 1585)
    assert 2*unit(2000)[0]-1 > 1 << 3799
    assert 2*unit(10)[0] < 1 << 19
    assert 2*unit(100000)[0]-1 > 10**57194
    assert 24*(57194000-1) > 31*44279000
    assert 95*(571940000-1)-100 > 100*543340000
    assert 4*1000 < 17*20*12 and 108*1000 < (590-12)*187
    assert (187-9*20)*13 > 9*9


def validate(rows, band, lo, last):
    # Independent checks. Rates and endpoints use thousandths.
    if band < 6:
        alpha, beta = BANDS[band:band+2]
        r, e = RATES[band]
        assert 9*r >= 1000 or 12*r >= 3*beta-2000
        assert 12*e >= 10000-3*alpha and 12*e >= 9*beta-2000
        assert 4*e >= min(3*beta, 3000, 8000-5*alpha)
    else:
        alpha = 949
        r, e = RATES[6]
    for idx, a, b, c, m, length, h in rows:
        assert idx == band and lo == a <= c <= b <= last
        assert min(h, m, length) > 0
        assert 1585000*m <= alpha*1899*a
        assert 10**6*(h-6) >= 1900*r*b+1900000*max(c-a, b-c)
        assert 10**6*(length+13-h)+1900*e*b <= 1584000*m
        lo = b + 1
    assert lo == last + 1


def bands():
    for i in range(6):
        yield i, 5000, 10**8
    yield 6, 10**8+1, 10**9


def read_receipt(path):
    with path.open() as inp:
        if inp.readline().strip() != HEAD:
            raise ValueError("wrong header")
        small = inp.readline().strip()
        if small != "small,1,4999,,,,,ok":
            raise ValueError("small check missing")
        rows = []
        for row in csv.reader(inp):
            if len(row) != 8 or row[-1] != "ok":
                raise ValueError(row)
            rows.append(tuple(map(int, row[:-1])))
    if sorted(rows) != rows or not all(0 <= row[0] <= 6 for row in rows):
        raise ValueError("check order and band numbers")
    for i, lo, last in bands():
        validate([row for row in rows if row[0] == i], i, lo, last)
    return rows


def request(binary, *args):
    return subprocess.check_output([binary, *map(str, args)], text=True).strip()


def calculate(binary, output, jobs):
    blocks = []
    for i, lo, last in bands():
        rows = [tuple(map(int, line.split(",")))
                for line in request(binary, "list", i, lo, last).splitlines()]
        validate(rows, i, lo, last)
        blocks.extend(rows)

    def run(row):
        if row is None:
            if request(binary, "small") != "small,1,4999,ok":
                raise ValueError("small check")
            return "small,1,4999,,,,,ok"
        result = request(binary, "run", *row[:3])
        if result != ",".join(map(str, row)) + ",ok":
            raise ValueError(result)
        return result

    results = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {pool.submit(run, row): row for row in
                 [None]+sorted(blocks, key=lambda b: -b[5])}
        for task in as_completed(tasks):
            results[tasks[task]] = task.result()
            if len(results) % 50 == 0:
                print(f"{len(results)} / {len(tasks)}", file=sys.stderr, flush=True)
    output.write_text("\n".join([HEAD, results[None]] + [results[row] for row in blocks]) + "\n")
    read_receipt(output)
    print(f"Verified small indices and {len(blocks)} intervals.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use Python -O")
    constants()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, help="check coverage only, without arithmetic rerun")
    parser.add_argument("--binary", type=Path, default=BASE/"pell_range")
    parser.add_argument("--output", type=Path, default=Path("checked.csv"))
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.receipt:
        checked = read_receipt(args.receipt)
        print(f"Coverage and size bounds only, {len(checked)} intervals.")
    else:
        calculate(args.binary.resolve(), args.output, args.jobs)
