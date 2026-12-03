import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_134652 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9938394685 (6 * i.val + j.val)) C)) := by
  refine ⟨⟨[⟨.or, [9, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [15, 8]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [20, 19]⟩, ⟨.and, [14, 17]⟩, ⟨.and, [18, 12]⟩, ⟨.or, [21, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
