import Std

/-! The gate vocabulary of LLVQM IR, shared by the exact semantics,
    executable machine and external encodings. Controls come first. -/
namespace LLVQM

inductive Gate where
  | id | x | y | z | h | s | sdg | t | tdg | sx
  | rx | ry | rz | p | u | u3 | gphase
  | cx | cy | cz | ch | swap | crx | cry | crz | cp | cu | ccx | cswap
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Gate

def all : List Gate :=
  [.id, .x, .y, .z, .h, .s, .sdg, .t, .tdg, .sx, .rx, .ry, .rz, .p, .u, .u3, .gphase,
   .cx, .cy, .cz, .ch, .swap, .crx, .cry, .crz, .cp, .cu, .ccx, .cswap]

def arity : Gate → Nat
  | .gphase => 0
  | .cx | .cy | .cz | .ch | .swap | .crx | .cry | .crz | .cp | .cu => 2
  | .ccx | .cswap => 3
  | _ => 1

def parameters : Gate → Nat
  | .rx | .ry | .rz | .p | .gphase | .crx | .cry | .crz | .cp => 1
  | .u | .u3 => 3
  | .cu => 4
  | _ => 0

def name : Gate → String
  | .id => "id" | .x => "x" | .y => "y" | .z => "z" | .h => "h"
  | .s => "s" | .sdg => "sdg" | .t => "t" | .tdg => "tdg" | .sx => "sx"
  | .rx => "rx" | .ry => "ry" | .rz => "rz" | .p => "p" | .u => "U"
  | .u3 => "u3" | .gphase => "gphase" | .cx => "cx" | .cy => "cy" | .cz => "cz"
  | .ch => "ch" | .swap => "swap" | .crx => "crx" | .cry => "cry"
  | .crz => "crz" | .cp => "cp" | .cu => "cu" | .ccx => "ccx" | .cswap => "cswap"

end Gate

end LLVQM
