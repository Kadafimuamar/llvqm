import LLVQM.IR.Agreement

/-! Successful checking entails conditional soundness. Realizations are
    separate witnesses, never obtained by assuming that checking succeeded. -/
noncomputable section
namespace LLVQM.IR
open LLVQM.Quantum Matrix

variable {R : Type} [CommRing R] [StarRing R]
variable {p : Program} {ls : List Line}

/-- If the phase theory is absent there is always a trivial character. -/
def trivialPhase (R : Type) [CommRing R] [StarRing R] : Phase R where
  u _ := 1
  zero := rfl
  add _ _ := (mul_one _).symm
  neg _ := by simp

structure Assignment (p : Program) (R : Type) [CommRing R] [StarRing R] where
  symbols : Symbols R
  phase : Phase R
  half : R
  laws : ∀ {n} {a b : Term n}, p.declared.law a b → ∀ ρ,
    a.eval (coefficientInterp symbols phase.u half) ρ = b.eval (coefficientInterp symbols phase.u half) ρ
  features : ∀ f ∈ p.assumptions,
    (Scalars.mk phase (p.coeffH.eval (coefficientInterp symbols phase.u half) Fin.elim0) half).supports f

def Assignment.interp (m : Assignment p R) : Interpretation R :=
  coefficientInterp m.symbols m.phase.u m.half

def Assignment.data (m : Assignment p R) : Scalars R :=
  ⟨m.phase, p.coeffH.eval m.interp Fin.elim0, m.half⟩

def Assignment.model (m : Assignment p R) : Model p.declared R :=
  ⟨m.interp, m.laws⟩

/-- The checked presentation also has a categorical interpretation. -/
theorem Assignment.preserves (m : Assignment p R) :
    CategoryTheory.Limits.PreservesFiniteProducts (evalFunctor m.model) :=
  eval_preservesFiniteProducts _

theorem Assignment.support (m : Assignment p R) {f} (hf : p.provides f) :
    m.data.supports f := by
  rcases hf with h | ⟨rfl, h | h⟩
  · exact m.features _ h
  · refine HadamardLaw.mk (m.laws h.1 Fin.elim0) ?_
    have norm := m.laws h.2 Fin.elim0
    change (1+1) * m.data.h * m.data.h = 1 at norm
    simpa only [one_add_one_eq_two] using norm
  · let s := (Term.const "s" : Term 0).eval m.interp Fin.elim0
    have sq := m.laws h.2.1 Fin.elim0
    change s*s = 1+1 at sq
    exact of_inverse (s := s) (m.laws h.1 Fin.elim0)
      (by simpa only [one_add_one_eq_two] using sq) (m.laws h.2.2 Fin.elim0)

/-- Lean clients can also discharge requirements with their own proof.
    The witness is indexed by the very program whose declarations are used. -/
def Discharged (p : Program) : Prop :=
  ∀ (S : Type) [CommRing S] [StarRing S] (m : Assignment p S),
    ∀ c ∈ p.code, ∀ f ∈ c.needs, m.data.supports f

theorem Valid.discharged (h : Valid ls p) : Discharged p :=
  fun _ _ _ m c hc f hf => m.support (h.2 c hc f hf)

def Program.Realizable (p : Program) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : StarRing S) (_ : Nontrivial S), Nonempty (Assignment p S)

def circuit (d : Scalars R) (n : ℕ) : List Call → Matrix (Basis n) (Basis n) R
  | [] => 1
  | c :: cs => circuit d n cs * Exact.denote d n c

theorem circuit_unitary (d : Scalars R) (n : ℕ) (cs : List Call)
    (ok : ∀ c ∈ cs, ∀ f ∈ c.needs, d.supports f) :
    circuit d n cs ∈ unitaryGroup (Basis n) R := by
  induction cs with
  | nil => exact (unitaryGroup _ _).one_mem
  | cons c cs ih =>
    exact (unitaryGroup _ _).mul_mem (ih fun v hv => ok v (List.mem_cons_of_mem _ hv))
      (Exact.unitary d n c (ok c (List.mem_cons_self ..)))

theorem read_unitary {s : String} (h : read s = .ok p) (m : Assignment p R) :
    circuit m.data p.qubits.length p.code ∈ unitaryGroup _ R := by
  obtain ⟨_,_,valid⟩ := frontend_sound h
  exact circuit_unitary _ _ _ (valid.discharged R m)

def amplitude (d : Scalars R) (p : Program) (i : Basis p.qubits.length) : R :=
  circuit d p.qubits.length p.code i (fun _ => false)

def observe (p : Program) (i : Basis p.qubits.length) : List Bool :=
  p.publicWires.map fun q => bitAt q i

def readoutWeight (d : Scalars R) (p : Program) (out : List Bool) : W R :=
  ∑ i : Basis p.qubits.length,
    if observe p i = out then weight (amplitude d p i) else 0

theorem weights_normalized {s : String} (h : read s = .ok p) (m : Assignment p R) :
    ∑ i : Basis p.qubits.length, weight (amplitude m.data p i) = 1 := by
  have e := mem_unitaryGroup_iff'.mp (read_unitary h m)
  let b : Basis p.qubits.length := fun _ => false
  have hb := congrArg (fun v : Matrix _ _ R => v b b) e
  rw [star_eq_conjTranspose] at hb
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at hb
  apply Subtype.ext
  change (W R).subtype (∑ i : Basis p.qubits.length, weight (amplitude m.data p i)) =
    (W R).subtype 1
  rw [map_sum, map_one]
  exact hb

def outcomes (p : Program) : Finset (List Bool) :=
  Finset.univ.image (observe p)

theorem readout_normalized {s : String} (h : read s = .ok p) (m : Assignment p R) :
    ∑ o ∈ outcomes p, readoutWeight m.data p o = 1 := by
  unfold readoutWeight
  rw [Finset.sum_comm, ← weights_normalized h m]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : observe p i ∈ outcomes p := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simp [hi]

theorem probability_sum {s : String} (h : read s = .ok p) (m : Assignment p R)
    (P : Probability R) :
    ∑ o ∈ outcomes p, P.p (readoutWeight m.data p o) = 1 :=
  P.normalized _ _ (readout_normalized h m)

end LLVQM.IR
