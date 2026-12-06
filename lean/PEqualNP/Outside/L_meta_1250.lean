import PEqualNP.Defs

-- L-meta-1250: a closed decidable statement about literal circuits, settled by kernel evaluation.
theorem PEqualNP.Outside.L_meta_1250 : PEqualNP.CircuitLowerBounds.HasLineDegree 5 (Finset.Ico 3 5) ({ gates := [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩], output := 9 } : PEqualNP.CircuitLowerBounds.Circuit) 1 ∧ ¬ PEqualNP.CircuitLowerBounds.HasLineDegree 5 (Finset.Ico 3 5) ({ gates := [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩], output := 9 } : PEqualNP.CircuitLowerBounds.Circuit) 0 := by
  decide +kernel
