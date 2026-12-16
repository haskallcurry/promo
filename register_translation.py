"""Construct the six-symbol Promo words used in the universality proof.

Rows are labelled tuples: ("inc" or "dec", register, next),
("jnz", register, nonzero, zero), or ("jump", next). None denotes halt.
"""


def units(delta):
    return "+" * delta if delta >= 0 else "-" * -delta


def translate(rows, entry):
    """Translate a finite labelled register program, with R1 as input and output."""
    numbers = {label: i for i, label in enumerate(rows, start=2)}
    if None in numbers:
        raise ValueError("None is reserved for halt")
    numbers[None] = 0
    main = "><" + "<+<" + units(numbers[entry]) + "#>>"
    labels = []
    helpers = []
    for label, instruction in rows.items():
        here = numbers[label]
        match instruction:
            case ("jump", dest):
                body = "<" + units(numbers[dest] - here) + ">"
            case (op, int(r), dest) if op in ("inc", "dec") and r >= 1:
                sign = "+" if op == "inc" else "-"
                body = ">" * r + sign + "<" * r + "<" + units(numbers[dest] - here) + ">"
            case ("jnz", int(r), yes, no) if r >= 1:
                helper = 2 + len(rows) + len(helpers)
                token = format(helper, "b").translate(str.maketrans("10", "#@"))
                body = "<" + units(numbers[no] - here) + ">" + ">" * r + token + "<" * r
                correction = units(numbers[yes] - numbers[no])
                helpers.append("<" * (r + 1) + correction + ">" * (r + 1))
            case _:
                raise ValueError(f"invalid register instruction {instruction!r}")
        labels.append(body)
    return "+-".join([main, "@#", *labels, *helpers])


def translate_signed(rows, entry):
    """Wrap a register program on natural codes with native signed input/output."""
    # Generated labels are tuples. The core gets a disjoint namespace, including
    # when a caller uses a tuple as a label. None in the core goes to the decoder.
    def core(label):
        return ("decode", "pair") if label is None else ("core", label)

    if None in rows:
        raise ValueError("None is reserved for halt")
    program = {}
    greatest_register = 1
    for label, ins in rows.items():
        if ins[0] == "jump":
            program[core(label)] = ("jump", core(ins[1]))
        else:
            op, register, *targets = ins
            greatest_register = max(greatest_register, register)
            program[core(label)] = (op, register, *(core(t) for t in targets))
    index, temp = greatest_register + 1, greatest_register + 2

    # Test x against 0, +1, -1, +2, -2, ... using R1 as the residual.
    start = ("encode", "start")
    program[start] = ("jnz", 1, ("down", "next"), core(entry))
    for phase, other, op in [("down", "up", "dec"), ("up", "down", "inc")]:
        program[phase, "next"] = ("inc", index, (phase, "residual"))
        program[phase, "residual"] = (op, 1, (phase, "save"))
        program[phase, "save"] = ("inc", temp, (phase, "consume"))
        program[phase, "consume"] = ("dec", index, (phase, "again"))
        program[phase, "again"] = ("jnz", index, (phase, "residual"), (phase, "restore"))
        program[phase, "restore"] = ("inc", index, (phase, "unsave"))
        program[phase, "unsave"] = ("dec", temp, (phase, "more"))
        program[phase, "more"] = ("jnz", temp, (phase, "restore"), (phase, "test"))
        program[phase, "test"] = ("jnz", 1, (other, "next"), ("encode", "copy"))
    program["encode", "copy"] = ("inc", 1, ("encode", "take"))
    program["encode", "take"] = ("dec", index, ("encode", "more"))
    program["encode", "more"] = ("jnz", index, ("encode", "copy"), core(entry))

    # Consume pairs in R1. Rebuild the magnitude at zero with the selected sign.
    def d(label):
        return ("decode", label)

    program[d("pair")] = ("jnz", 1, d("first"), d("even"))
    program[d("first")] = ("dec", 1, d("parity"))
    program[d("parity")] = ("jnz", 1, d("second"), d("odd"))
    program[d("second")] = ("dec", 1, d("count"))
    program[d("count")] = ("inc", index, d("pair"))
    program[d("odd")] = ("inc", 1, d("positive"))
    for test, op in [("positive", "inc"), ("even", "dec")]:
        program[d(test)] = ("jnz", index, d(test + " unit"), None)
        program[d(test + " unit")] = (op, 1, d(test + " take"))
        program[d(test + " take")] = ("dec", index, d(test))
    return translate(program, start)
