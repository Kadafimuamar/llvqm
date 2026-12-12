import LLVQM.IR

/-! Compatibility for the original .llq reader. Re-export the projections
    and constructors in their own namespaces too. Exporting the types alone
    does not make qualified references like LLQ.Call.gate resolve. -/
namespace LLVQM.LLQ

export LLVQM.IR (Symbol Term Interpretation Theory Model Derives derivation_sound subst_congr
  Operations PostfixStep Postfix ParsesTerm readTerm readTerm_sound term_exists
  Line Tokens fields lex Lexes lex_sound Grammar decode parse decode_sound parse_sound
  Piece Angle ident FieldsOf fieldsOf_map Numerator Fraction ParsesPiece ParsesAngle
  piece? angle? piece_sound angle_sound Equation Feature Call Program feature? adj
  address ResolvesWire address_sound Operands Fits Step Elaborates elaborate scan
  Valid infer_sound check check_sound read frontend_sound)

namespace Symbol
export LLVQM.IR.Symbol (zero one neg adj add mul half phase named)
end Symbol
namespace Term
export LLVQM.IR.Term (var app eqDec subst eval subst_id subst_comp eval_subst const bin)
end Term
namespace Theory
export LLVQM.IR.Theory (mk law)
end Theory
namespace Model
export LLVQM.IR.Model (mk interp satisfies)
end Model
namespace Derives
export LLVQM.IR.Derives (given refl symm trans app subst)
end Derives
namespace PostfixStep
export LLVQM.IR.PostfixStep (zero one two h neg star add mul var named)
end PostfixStep
namespace Postfix
export LLVQM.IR.Postfix (nil cons)
end Postfix
namespace Line
export LLVQM.IR.Line (theory use op law bind angle qubit gate measure tokens)
end Line
namespace Lexes
export LLVQM.IR.Lexes (nil blank row)
end Lexes
namespace Piece
export LLVQM.IR.Piece (mk factor symbol)
end Piece
namespace FieldsOf
export LLVQM.IR.FieldsOf (nil cons)
end FieldsOf
namespace Numerator
export LLVQM.IR.Numerator (radian positive negative scaled)
end Numerator
namespace Fraction
export LLVQM.IR.Fraction (whole divided)
end Fraction
namespace ParsesPiece
export LLVQM.IR.ParsesPiece (intro)
end ParsesPiece
namespace Equation
export LLVQM.IR.Equation (mk vars lhs rhs)
end Equation
namespace Feature
export LLVQM.IR.Feature (hadamard phase cyclotomic half)
end Feature
namespace Call
export LLVQM.IR.Call (mk gate args wires needs)
end Call
namespace Program
export LLVQM.IR.Program (mk theory ops laws imports hTerm params qubits code outputs
  needs assumptions declared declared_sound coeffH explicitH inverseH provides decl fresh)
end Program
namespace Step
export LLVQM.IR.Step (theory use op law bindH angle qubit gate measure)
end Step
namespace Elaborates
export LLVQM.IR.Elaborates (nil cons)
end Elaborates

end LLVQM.LLQ
