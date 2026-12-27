import ShapeDraft

namespace Sulaiman

theorem avoid_midpoint_residue {k q : ℕ} (hlarge : q + 3 < k) (hq : q.Prime)
    (hminus : (k-3).Prime) (hplus : (k+3).Prime) :
    (k+3)%q ≠ 0 ∧ (k-3)%q ≠ 0 := by
  constructor
  · intro z
    have eq := (Nat.prime_dvd_prime_iff_eq hq hplus).1 (Nat.dvd_of_mod_eq_zero z)
    omega
  · intro z
    have eq := (Nat.prime_dvd_prime_iff_eq hq hminus).1 (Nat.dvd_of_mod_eq_zero z)
    omega

private theorem allowed_root_seven (a r : ℕ)
    (ha : a = 4 ∨ a = 50) (hr : r < 7)
    (plus : (a*r*r+3)%7 ≠ 0) (minus : (a*r*r+4)%7 ≠ 0) :
    (a=4 → r ≠ 1 ∧ r ≠ 6) ∧ (a=50 → r ≠ 2 ∧ r ≠ 5) := by
  rcases ha with h | h <;> subst a <;> interval_cases r <;> norm_num at *

theorem seven_obstruction {u : ℕ} (a : ℕ) (ha : a = 4 ∨ a = 50)
    (hlarge : 10 < a*u^2)
    (hminus : (a*u^2-3).Prime) (hplus : (a*u^2+3).Prime) :
    (a=4 → u%7 ≠ 1 ∧ u%7 ≠ 6) ∧ (a=50 → u%7 ≠ 2 ∧ u%7 ≠ 5) := by
  obtain ⟨plus, minus⟩ := avoid_midpoint_residue (by omega : 7+3<a*u^2)
    (by decide : Nat.Prime 7) hminus hplus
  have u2 : (a*u^2)%7 = (a*(u%7)*(u%7))%7 := by
    have hmod : u ≡ u%7 [MOD 7] := (Nat.mod_mod _ _).symm
    have h := (Nat.ModEq.refl a).mul (hmod.mul hmod)
    simpa only [Nat.ModEq, pow_two, mul_assoc] using h
  have plus' : (a*(u%7)*(u%7)+3)%7 ≠ 0 := by
    rw [Nat.add_mod _ 3 7, ← u2, ← Nat.add_mod]
    exact plus
  have minus' : (a*(u%7)*(u%7)+4)%7 ≠ 0 := by
    have he : (a*u^2-3)%7 = (a*u^2+4)%7 := by omega
    rw [he] at minus
    rw [Nat.add_mod _ 4 7, ← u2, ← Nat.add_mod]
    exact minus
  exact allowed_root_seven a _ ha (Nat.mod_lt _ (by decide)) plus' minus'

theorem refined_bad_terms {n k : ℕ} (hk : k ∈ sulaimanTerms n)
    (hbad : sulaimanGcd k ≠ 2) :
    (∃ u : ℕ, k=4*u^2 ∧ u%7 ≠ 1 ∧ u%7 ≠ 6) ∨
    (∃ u : ℕ, k=50*u^2 ∧ u%7 ≠ 2 ∧ u%7 ≠ 5) := by
  obtain h | h := SulaimanShape.bad_mid_refined hk hbad
  all_goals
    simp only [sulaimanTerms, Finset.mem_filter, Finset.mem_Icc] at hk
    have large : 10 < k := by
      by_contra! hsmall
      have lower := hk.1.1
      interval_cases k
      all_goals try (norm_num at hk)
      all_goals first
        | exact (by decide : ¬ (sulaimanGcd 8).Prime) hk.2
        | exact hbad (by decide : sulaimanGcd 10 = 2)
  · obtain ⟨u, rfl⟩ := h
    exact Or.inl ⟨u, rfl, (seven_obstruction 4 (by decide) large hk.2.1 hk.2.2.1).1 rfl⟩
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, rfl, (seven_obstruction 50 (by decide) large hk.2.1 hk.2.2.1).2 rfl⟩

end Sulaiman

#print axioms Sulaiman.seven_obstruction
#print axioms Sulaiman.refined_bad_terms
