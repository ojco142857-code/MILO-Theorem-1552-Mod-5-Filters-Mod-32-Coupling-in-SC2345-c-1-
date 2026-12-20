import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Teorema #1552 de MILO (`filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`)

Extracto autocontenido del Teorema #1552 del Índice Maestro de MILO, correspondiente a los
filtros exactos módulo `5` en `#2–#5 SC` (`EqD:r`) y el cierre cruzado incondicional
`mod 5 × mod 32` en rama directa (`FORMAL_N3/ProyeccionDosBloquesC1_y_Delta48C2_8_159.lean`,
líneas 288–419, Sección 8.159).

- Autor: Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia).
- Verificación: Lean 4.36.0 + Mathlib (`0 sorry`, sin `native_decide`, axiomas estándar).
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_159

/-- **Teorema #1552 del Índice Maestro de MILO (`filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`,
Sección 8.159):** Filtros exactos `mod 5` en ramas directa y conjugada de `#2–#5 SC` (`EqD:r`)
y cierre cruzado incondicional `mod 5 × mod 32` en rama directa. -/
theorem filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159 :
    -- (1) Rama directa mod 5: V ∈ {1, 2} → k = 1; V ∈ {3, 4} → k = 2
    (∀ (W g1 g2 k V : ℤ), W % 5 ≠ 0 → (k = 1 ∨ k = 2) → (g1 = k * W ∨ g1 = -k * W) →
      (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5 →
      ((V % 5 = 1 ∨ V % 5 = 2) → k = 1) ∧
      ((V % 5 = 3 ∨ V % 5 = 4) → k = 2)) ∧
    -- (2) Rama conjugada mod 5: V ∈ {1, 3} → k = 1; V ∈ {2, 4} → k = 3
    (∀ (W g1 g2 k V : ℤ), W % 5 ≠ 0 → (k = 1 ∨ k = 3) → (|g1 + g2| = k * W ∨ |g1 - g2| = k * W) →
      (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5 →
      ((V % 5 = 1 ∨ V % 5 = 3) → k = 1) ∧
      ((V % 5 = 2 ∨ V % 5 = 4) → k = 3)) ∧
    -- (3) Cierre cruzado mod 5 × mod 32 en rama directa (W ≡ 1 mod 16, g1² + g2² impar)
    (∀ (W g1 g2 k V : ℤ), 0 < W → W % 16 = 1 → W % 5 ≠ 0 → (g1 ^ 2 + g2 ^ 2) % 2 = 1 →
      (k = 1 ∨ k = 2) → (g1 = k * W ∨ g1 = -k * W) →
      (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5 →
      ((V % 5 = 1 ∨ V % 5 = 2) →
        (g1 ^ 2 + g2 ^ 2) % 32 ≠ 13 ∧ (g1 ^ 2 + g2 ^ 2) % 32 ≠ 21 ∧ (g1 ^ 2 + g2 ^ 2) % 32 ≠ 29) ∧
      ((V % 5 = 3 ∨ V % 5 = 4) → 4 * W ^ 2 < g1 ^ 2 + g2 ^ 2)) := by
  have hsq5 : ∀ z : ℤ, (z ^ 2) % 5 = 0 ∨ (z ^ 2) % 5 = 1 ∨ (z ^ 2) % 5 = 4 := by
    intro z
    have hsq : (z ^ 2) % 5 = ((z % 5) * (z % 5)) % 5 := by rw [sq, Int.mul_emod]
    have h5 : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega
  have hW2_5 : ∀ W : ℤ, W % 5 ≠ 0 → (W ^ 2) % 5 = 1 ∨ (W ^ 2) % 5 = 4 := by
    intro W hW
    have hsq : (W ^ 2) % 5 = ((W % 5) * (W % 5)) % 5 := by rw [sq, Int.mul_emod]
    have h5 : W % 5 = 1 ∨ W % 5 = 2 ∨ W % 5 = 3 ∨ W % 5 = 4 := by omega
    rcases h5 with h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega
  have hdir : ∀ (W g1 g2 k V : ℤ), W % 5 ≠ 0 → (k = 1 ∨ k = 2) → (g1 = k * W ∨ g1 = -k * W) →
      (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5 →
      ((V % 5 = 1 ∨ V % 5 = 2) → k = 1) ∧ ((V % 5 = 3 ∨ V % 5 = 4) → k = 2) := by
    intro W g1 g2 k V hW hk hg1 hmod
    have hg1_sq : g1 ^ 2 = k ^ 2 * W ^ 2 := by rcases hg1 with rfl | rfl <;> ring
    have hg2_5 := hsq5 g2
    have hW2 := hW2_5 W hW
    have hVW : (V * W ^ 2) % 5 = ((V % 5) * ((W ^ 2) % 5)) % 5 := Int.mul_emod V (W ^ 2) 5
    have hsum_5 : (g1 ^ 2 + g2 ^ 2) % 5 = ((k ^ 2 * ((W ^ 2) % 5)) % 5 + (g2 ^ 2) % 5) % 5 := by
      rw [hg1_sq, Int.add_emod]
      have hkm : (k ^ 2 * W ^ 2) % 5 = (k ^ 2 * ((W ^ 2) % 5)) % 5 := by
        rw [Int.mul_emod, Int.mul_emod (k ^ 2) ((W ^ 2) % 5), Int.emod_emod]
      rw [hkm]
    constructor
    · intro hV
      rcases hk with rfl | rfl
      · rfl
      · exfalso
        rw [hVW, hsum_5] at hmod
        rcases hV with hV | hV <;> rcases hW2 with hW2 | hW2 <;> rcases hg2_5 with hg2 | hg2 | hg2 <;>
          rw [hV, hW2, hg2] at hmod <;> norm_num at hmod
    · intro hV
      rcases hk with rfl | rfl
      · exfalso
        rw [hVW, hsum_5] at hmod
        rcases hV with hV | hV <;> rcases hW2 with hW2 | hW2 <;> rcases hg2_5 with hg2 | hg2 | hg2 <;>
          rw [hV, hW2, hg2] at hmod <;> norm_num at hmod
      · rfl
  refine ⟨hdir, ?_, ?_⟩
  · -- (2) Rama conjugada mod 5
    intro W g1 g2 k V hW hk hbranch hmod
    have hid : 2 * (g1 ^ 2 + g2 ^ 2) = (g1 + g2) ^ 2 + (g1 - g2) ^ 2 := by ring
    have hex_m : ∃ m : ℤ, 2 * (g1 ^ 2 + g2 ^ 2) = k ^ 2 * W ^ 2 + m ^ 2 := by
      rcases hbranch with h1 | h1
      · refine ⟨g1 - g2, ?_⟩
        have hsq : (g1 + g2) ^ 2 = k ^ 2 * W ^ 2 := by
          have := congrArg (fun x => x ^ 2) h1; rw [sq_abs] at this; linarith
        linarith
      · refine ⟨g1 + g2, ?_⟩
        have hsq : (g1 - g2) ^ 2 = k ^ 2 * W ^ 2 := by
          have := congrArg (fun x => x ^ 2) h1; rw [sq_abs] at this; linarith
        linarith
    rcases hex_m with ⟨m, hm_eq⟩
    have hm5 := hsq5 m
    have hW2 := hW2_5 W hW
    have h2mod : (k ^ 2 * W ^ 2 + m ^ 2) % 5 = (2 * (V * W ^ 2)) % 5 := by
      rw [← hm_eq, Int.mul_emod, hmod, ← Int.mul_emod]
    have hL : (k ^ 2 * W ^ 2 + m ^ 2) % 5 = ((k ^ 2 * ((W ^ 2) % 5)) % 5 + (m ^ 2) % 5) % 5 := by
      rw [Int.add_emod]
      have hkm : (k ^ 2 * W ^ 2) % 5 = (k ^ 2 * ((W ^ 2) % 5)) % 5 := by
        rw [Int.mul_emod, Int.mul_emod (k ^ 2) ((W ^ 2) % 5), Int.emod_emod]
      rw [hkm]
    have hR : (2 * (V * W ^ 2)) % 5 = (2 * ((V % 5) * ((W ^ 2) % 5))) % 5 := by
      rw [Int.mul_emod, Int.mul_emod V (W ^ 2) 5, ← Int.mul_emod]
    rw [hL, hR] at h2mod
    constructor
    · intro hV
      rcases hk with rfl | rfl
      · rfl
      · exfalso
        rcases hV with hV | hV <;> rcases hW2 with hW2 | hW2 <;> rcases hm5 with hm | hm | hm <;>
          rw [hV, hW2, hm] at h2mod <;> norm_num at h2mod
    · intro hV
      rcases hk with rfl | rfl
      · exfalso
        rcases hV with hV | hV <;> rcases hW2 with hW2 | hW2 <;> rcases hm5 with hm | hm | hm <;>
          rw [hV, hW2, hm] at h2mod <;> norm_num at h2mod
      · rfl
  · -- (3) Cierre cruzado mod 5 × mod 32 en rama directa
    intro W g1 g2 k V hW hW16 hW5 hodd hk hg1 hmod
    have ⟨hV12, hV34⟩ := hdir W g1 g2 k V hW5 hk hg1 hmod
    have hW2_32 : (W ^ 2) % 32 = 1 := by
      rcases Int.dvd_of_emod_eq_zero (by omega : (W - 1) % 16 = 0) with ⟨t, ht⟩
      have hW_eq : W = 16 * t + 1 := by linarith
      rw [hW_eq]
      have : (16 * t + 1) ^ 2 = 32 * (8 * t ^ 2 + t) + 1 := by ring
      rw [this]; omega
    constructor
    · intro hV
      have hk1 := hV12 hV
      subst hk1
      have hg1_2 : g1 ^ 2 = W ^ 2 := by rcases hg1 with rfl | rfl <;> ring
      have hg2_even : g2 % 2 = 0 := by
        have hW2_2 : (W ^ 2) % 2 = 1 := by omega
        have : (g2 ^ 2) % 2 = 0 := by rw [hg1_2] at hodd; omega
        have hsq : (g2 ^ 2) % 2 = ((g2 % 2) * (g2 % 2)) % 2 := by rw [sq, Int.mul_emod]
        have h01 : g2 % 2 = 0 ∨ g2 % 2 = 1 := by omega
        rcases h01 with h | h <;> rw [h] at hsq <;> omega
      rcases Int.dvd_of_emod_eq_zero hg2_even with ⟨t, ht⟩
      have hg2_sq : g2 ^ 2 = 4 * t ^ 2 := by rw [ht]; ring
      have ht8 : (t ^ 2) % 8 = 0 ∨ (t ^ 2) % 8 = 1 ∨ (t ^ 2) % 8 = 4 := by
        have hsq : (t ^ 2) % 8 = ((t % 8) * (t % 8)) % 8 := by rw [sq, Int.mul_emod]
        have h8 : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
            t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
        rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> omega
      rw [hg1_2, hg2_sq]
      rcases ht8 with h0 | h1 | h4 <;> refine ⟨by omega, by omega, by omega⟩
    · intro hV
      have hk2 := hV34 hV
      subst hk2
      have hg1_4 : g1 ^ 2 = 4 * W ^ 2 := by rcases hg1 with rfl | rfl <;> ring
      have hg2_ne0 : g2 ≠ 0 := by intro h0; subst h0; rw [hg1_4] at hodd; omega
      have hg2_pos : 0 < g2 ^ 2 := sq_pos_of_ne_zero hg2_ne0
      linarith

#print axioms filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159

end CuadradosMagicos3x3.Nivel3.Seccion8_159
