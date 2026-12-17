"""Regenerate the upper bounds for steps 1920 through 2560 in PrecisionFee.lean."""

from fractions import Fraction
from math import ceil
from pathlib import Path
import re

CAP = 1920
END = 2560
STEP = 4
SCALE = 10**10
TAIL = 28000


def knots(text):
    # LinearProfile stores nine knots per row in little-endian order.
    rows = re.findall(r"\d{10}(?:_\d{10})+", text)
    return [0] * 16 + [int(v) for row in rows for v in reversed(row.split("_"))]


def inputs():
    source = Path(__file__).resolve().parents[1] / "Legendre" / "LinearProfile.lean"
    table = source.read_text().split("private def knot")[0].split("if neg then")[1]
    lower, upper = map(knots, table.split("else"))

    def fee(s, current, opposite):
        i, m = divmod(s, 20)
        cell = 40 * (1000 * (i + 1) - 1) * current[i + 1] + 50 * (20 - m) * (
            (21 - m) * opposite[i - 16] + (19 + m) * opposite[i - 15]
        )
        return Fraction(cell * SCALE, 40 * (50 * s - 1) * 10**9)

    return {
        s: max(fee(s, lower, upper), fee(s, upper, lower))
        for s in range(CAP - 320, CAP, STEP)
    }


def generate():
    # Solve the delayed recurrence backwards. For each cell use the
    # largest slope required at the left endpoint, rounded up.
    values = inputs()
    values.update({s: 0 for s in range(CAP, END, STEP)})
    values[END] = TAIL
    for _ in range(100):
        previous = values.copy()
        for s in reversed(range(CAP, END, STEP)):
            slope = ceil(Fraction(50 * (values[s] + values[s - 320]), 50 * CAP + 49))
            values[s] = values[s + STEP] + STEP * slope
        if values == previous:
            return [str(values[s]) for s in range(CAP, END + 1, STEP)]
    raise ArithmeticError("precision bounds did not stabilize")


if __name__ == "__main__":
    data = generate()
    print(",\n     ".join(",".join(data[i:i + 10]) for i in range(0, len(data), 10)))
