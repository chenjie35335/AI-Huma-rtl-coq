"""VerilRocq custom front end for nut-proof's Chisel-emitted action checker."""
import hashlib
import re

from generation.sv.transforms import expand, specialize, require
from verification.picorv32.custom import lower_reference_division

TOP = ROCQ_UNIT = 'CheckerWithAction'
SOURCE_STYLE = True
SOURCE = TOP + '.sv'


def prepare(source_dir, records, *, source_properties):
    source = source_dir / SOURCE
    defines = ['SYNTHESIS']  # suppress diagnostics, preserve immediate assertions
    expanded = expand([source], defines, source_properties=source_properties)
    data = source.read_bytes()
    lines = data.decode().splitlines()
    assertions = source_properties[TOP]
    require(len(assertions) == len(re.findall(r'^\s*assert\(', data.decode(), re.M)),
            'Checker assertion count changed during macro expansion')
    for prop in assertions:
        line = lines[prop['line'] - 1]
        loc = re.search(r'@\[(.*?/Checker\.scala) (\d+):(\d+)\]', line)
        require(loc is not None, f'Missing assertion provenance: {line}')
        prop['reference_source'] = ':'.join(loc.groups())
    records.append(dict(category='H01.checker', sha256=hashlib.sha256(data).hexdigest(),
                        assertions=len(assertions)))
    return specialize(expanded, TOP, records), expanded, defines


def prepare_datapath(text, records):
    return text


def finish(text, records):
    # Use VerilRocq's signed magnitude conversion. A zero divisor exposes
    # fresh arbitrary input bits, preserving the reference's outer RV32 mux.
    return lower_reference_division(text, TOP, records)
