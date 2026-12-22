/-!
# GeneralPuzzle.Spectator

Abstract formalization of the **General Spectator Inclusion-Exclusion Theorem**
(Phase 1 reduction for arbitrary puzzles).

Given an abstract spectator system (`SpectatorSystem Sub G`) and a downward-closed
finite family `F : List Sub` (without duplicates) with bounded spectator diameter `D`,
`abstract_spectator_inclusion_exclusion` proves that for **every** initial scramble
word `W : List G`, there exists a Phase-1 solver word `Q : List G` of length
`≤ D * F.length` such that `sys.isId S (sys.proj S (W ++ Q))` holds simultaneously
for **every** `S ∈ F`.
-/

namespace GeneralPuzzle

/-- Abstract axiomatization of a spectator projection system on words over `G`. -/
structure SpectatorSystem (Sub G : Type) where
  sub : Sub → Sub → Prop
  inter : Sub → Sub → Sub
  card : Sub → Nat
  inSub : Sub → List G → Prop
  proj : Sub → List G → List G
  isId : Sub → List G → Prop
  -- Order / intersection / cardinality properties
  inter_sub_left : ∀ T S, sub (inter T S) T
  inter_sub_right : ∀ T S, sub (inter T S) S
  inter_eq_left : ∀ T S, sub T S → inter T S = T
  inter_card_lt : ∀ T S, card T ≤ card S → T ≠ S → card (inter T S) < card S
  -- Word projection properties
  proj_inSub : ∀ S W, inSub S (proj S W)
  proj_append : ∀ S W₁ W₂, proj S (W₁ ++ W₂) = proj S W₁ ++ proj S W₂
  proj_nest : ∀ T S W, proj T (proj S W) = proj (inter T S) W
  proj_of_inSub : ∀ S W, inSub S W → proj S W = W
  proj_inSub_inter : ∀ T S U, inSub S U → proj T U = proj (inter T S) U
  -- Group-action laws on spectator spaces `Z_S` (all immediate for any homomorphism `G* → Aut(Z_S)`)
  isId_nil : ∀ S, isId S []
  isId_append : ∀ S W₁ W₂, isId S W₁ → isId S W₂ → isId S (W₁ ++ W₂)
  isId_cancel_left : ∀ S W₁ W₂, isId S W₁ → isId S (W₁ ++ W₂) → isId S W₂
  isId_insert_mid : ∀ S A M B, isId S M → isId S (A ++ B) → isId S (A ++ M ++ B)
  -- Core spectator axioms: subspace restriction & identity lifting
  subspace_restrict : ∀ T S W, sub T S → inSub S W → isId S W → isId T (proj T W)
  lift_identity : ∀ T S U, sub T S → inSub T U → isId T U → isId S U

/-- Helper: `proj S [] = []` follows directly from `proj_append`. -/
theorem SpectatorSystem.proj_nil {Sub G : Type} (sys : SpectatorSystem Sub G) (S : Sub) :
    sys.proj S [] = [] := by
  have h1 := sys.proj_append S [] []
  simp only [List.nil_append] at h1
  have hlen := congrArg List.length h1
  simp only [List.length_append] at hlen
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Single cardinality-layer step of the spectator inclusion-exclusion induction. -/
theorem spectator_layer_step {Sub G : Type} (sys : SpectatorSystem Sub G)
    (D r : Nat)
    (F : List Sub)
    (hdown : ∀ S ∈ F, ∀ T, sys.sub T S → T ∈ F)
    (hdiam : ∀ S ∈ F, ∀ V, sys.inSub S V →
      ∃ U, sys.inSub S U ∧ U.length ≤ D ∧ sys.isId S (V ++ U))
    (W : List G)
    (hprev : ∀ T ∈ F, sys.card T < r → sys.isId T (sys.proj T W))
    (layer : List Sub)
    (hlayer_sub : ∀ S ∈ layer, S ∈ F ∧ sys.card S = r)
    (hlayer_nodup : layer.Nodup) :
    ∃ Q : List G, Q.length ≤ D * layer.length ∧
      (∀ T ∈ F, sys.card T < r → sys.isId T (sys.proj T (W ++ Q))) ∧
      (∀ S ∈ layer, sys.isId S (sys.proj S (W ++ Q))) := by
  -- Step 1: For each `S ∈ layer`, produce a cancelling word `U_S ∈ G(S)` of length `≤ D`
  -- that projects to identity on every `T` with `sub T S` and `card T < r`.
  have hsingle : ∀ S ∈ layer,
      ∃ U : List G, sys.inSub S U ∧ U.length ≤ D ∧
        sys.isId S (sys.proj S W ++ U) ∧
        (∀ T, sys.sub T S → sys.card T < r → sys.isId T (sys.proj T U)) := by
    intro S hS
    have ⟨hSF, _⟩ := hlayer_sub S hS
    rcases hdiam S hSF (sys.proj S W) (sys.proj_inSub S W) with ⟨U, hUin, hUlen, hUid⟩
    refine ⟨U, hUin, hUlen, hUid, ?_⟩
    intro T hTS hTlt
    have hTF : T ∈ F := hdown S hSF T hTS
    have hW0_in : sys.inSub S (sys.proj S W ++ U) := by
      have heq : sys.proj S (sys.proj S W ++ U) = sys.proj S W ++ U := by
        rw [sys.proj_append, sys.proj_of_inSub S _ (sys.proj_inSub S W),
            sys.proj_of_inSub S U hUin]
      rw [← heq]
      exact sys.proj_inSub S _
    have hres := sys.subspace_restrict T S (sys.proj S W ++ U) hTS hW0_in hUid
    rw [sys.proj_append, sys.proj_nest, sys.inter_eq_left T S hTS] at hres
    exact sys.isId_cancel_left T (sys.proj T W) (sys.proj T U) (hprev T hTF hTlt) hres
  -- Step 2: Induct over `layer` to concatenate all `U_S` without mutual interference.
  have hbuild : ∀ (L : List Sub),
      (∀ S ∈ L, S ∈ F ∧ sys.card S = r) →
      L.Nodup →
      (∀ S ∈ L, ∃ U : List G, sys.inSub S U ∧ U.length ≤ D ∧
        sys.isId S (sys.proj S W ++ U) ∧
        (∀ T, sys.sub T S → sys.card T < r → sys.isId T (sys.proj T U))) →
      ∃ Q : List G, Q.length ≤ D * L.length ∧
        (∀ S', sys.card S' ≤ r → S' ∉ L → sys.isId S' (sys.proj S' Q)) ∧
        (∀ S ∈ L, sys.isId S (sys.proj S (W ++ Q))) := by
    intro L
    induction L with
    | nil =>
      intro _ _ _
      refine ⟨[], by simp, ?_, ?_⟩
      · intro S' _ _
        rw [sys.proj_nil]
        exact sys.isId_nil S'
      · intro S hS; simp at hS
    | cons S₀ Ls ih =>
      intro hLsub hLnodup hLsing
      rcases List.nodup_cons.mp hLnodup with ⟨hS₀_not, hLs_nodup⟩
      have ⟨_, hS₀card⟩ := hLsub S₀ (by simp)
      rcases hLsing S₀ (by simp) with ⟨U₀, hU₀in, hU₀len, hU₀id, hU₀prop⟩
      rcases ih (fun S hS => hLsub S (by simp [hS])) hLs_nodup
          (fun S hS => hLsing S (by simp [hS])) with ⟨Q', hQ'len, hQ'out, hQ'in⟩
      have hU₀_other : ∀ S', sys.card S' ≤ r → S' ≠ S₀ → sys.isId S' (sys.proj S' U₀) := by
        intro S' hle hne
        have hlt : sys.card (sys.inter S' S₀) < r := by
          rw [← hS₀card]
          exact sys.inter_card_lt S' S₀ (hS₀card.symm ▸ hle) hne
        have hsubR : sys.sub (sys.inter S' S₀) S₀ := sys.inter_sub_right S' S₀
        have hsubL : sys.sub (sys.inter S' S₀) S' := sys.inter_sub_left S' S₀
        have hid_inter : sys.isId (sys.inter S' S₀) (sys.proj (sys.inter S' S₀) U₀) :=
          hU₀prop (sys.inter S' S₀) hsubR hlt
        rw [sys.proj_inSub_inter S' S₀ U₀ hU₀in]
        exact sys.lift_identity (sys.inter S' S₀) S' (sys.proj (sys.inter S' S₀) U₀)
          hsubL (sys.proj_inSub _ _) hid_inter
      refine ⟨U₀ ++ Q', ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.mul_succ]
        omega
      · intro S' hle hnot
        have hne : S' ≠ S₀ := fun h => hnot (by simp [h])
        have hnotLs : S' ∉ Ls := fun h => hnot (by simp [h])
        rw [sys.proj_append]
        exact sys.isId_append S' _ _ (hU₀_other S' hle hne) (hQ'out S' hle hnotLs)
      · intro S hS
        simp only [List.mem_cons] at hS
        rcases hS with rfl | hSLs
        · rw [sys.proj_append, sys.proj_append, sys.proj_of_inSub S U₀ hU₀in,
              ← List.append_assoc]
          exact sys.isId_append S _ _ hU₀id (hQ'out S (by omega) hS₀_not)
        · have hne : S ≠ S₀ := fun h => hS₀_not (h ▸ hSLs)
          have hScard : sys.card S = r := (hLsub S (by simp [hSLs])).2
          rw [sys.proj_append, sys.proj_append, ← List.append_assoc]
          have hprevS : sys.isId S (sys.proj S W ++ sys.proj S Q') := by
            rw [← sys.proj_append]
            exact hQ'in S hSLs
          exact sys.isId_insert_mid S (sys.proj S W) (sys.proj S U₀) (sys.proj S Q')
            (hU₀_other S (by omega) hne) hprevS
  rcases hbuild layer hlayer_sub hlayer_nodup hsingle with ⟨Q, hQlen, hQout, hQin⟩
  refine ⟨Q, hQlen, ?_, hQin⟩
  intro T hTF hTlt
  have hTnot : T ∉ layer := by
    intro hmem
    have hcard := (hlayer_sub T hmem).2
    omega
  rw [sys.proj_append]
  exact sys.isId_append T _ _ (hprev T hTF hTlt) (hQout T (by omega) hTnot)

/-- Helper: filtering a list into `card < k` and `card = k` partitions `card < k + 1`. -/
theorem length_filter_lt_succ {Sub : Type} (card : Sub → Nat) (F : List Sub) (k : Nat) :
    (F.filter (fun S => decide (card S < k))).length +
      (F.filter (fun S => decide (card S = k))).length =
    (F.filter (fun S => decide (card S < k + 1))).length := by
  induction F with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    by_cases hlt : card a < k
    · have hne : ¬ (card a = k) := by omega
      have hlt1 : card a < k + 1 := by omega
      simp [hlt, hne, hlt1]
      omega
    · by_cases heq : card a = k
      · have hlt1 : card a < k + 1 := by omega
        simp [heq]
        omega
      · have hlt1 : ¬ (card a < k + 1) := by omega
        simp [hlt, heq, hlt1]
        exact ih

/-- Helper: `filter` preserves `Nodup`. -/
theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  h.sublist (List.filter_sublist)

/-- **General Abstract Spectator Inclusion-Exclusion Theorem.**
    For any downward-closed duplicate-free family `F` whose subsets all have `card S < R`
    and bounded spectator diameter `D`, and for ANY initial word `W`, there exists a
    solver word `Q` of length `≤ D * F.length` such that `sys.isId S (sys.proj S (W ++ Q))`
    holds simultaneously for every `S ∈ F`. -/
theorem abstract_spectator_inclusion_exclusion {Sub G : Type} (sys : SpectatorSystem Sub G)
    (D R : Nat) (F : List Sub) (hF_nodup : F.Nodup)
    (hF_bound : ∀ S ∈ F, sys.card S < R)
    (hdown : ∀ S ∈ F, ∀ T, sys.sub T S → T ∈ F)
    (hdiam : ∀ S ∈ F, ∀ V, sys.inSub S V →
      ∃ U, sys.inSub S U ∧ U.length ≤ D ∧ sys.isId S (V ++ U))
    (W : List G) :
    ∃ Q : List G, Q.length ≤ D * F.length ∧
      ∀ S ∈ F, sys.isId S (sys.proj S (W ++ Q)) := by
  -- Induct on `r = 0, 1, ..., R`
  have hind : ∀ r, ∃ Q : List G,
      Q.length ≤ D * (F.filter (fun S => decide (sys.card S < r))).length ∧
      ∀ T ∈ F, sys.card T < r → sys.isId T (sys.proj T (W ++ Q)) := by
    intro r
    induction r with
    | zero =>
      refine ⟨[], by simp, ?_⟩
      intro T _ hlt
      exact absurd hlt (Nat.not_lt_zero _)
    | succ r ih =>
      rcases ih with ⟨Qr, hQr_len, hQr_inv⟩
      let layer := F.filter (fun S => decide (sys.card S = r))
      have hlayer_sub : ∀ S ∈ layer, S ∈ F ∧ sys.card S = r := by
        intro S hS
        simp only [layer, List.mem_filter, decide_eq_true_eq] at hS
        exact hS
      have hlayer_nodup : layer.Nodup := nodup_filter _ hF_nodup
      rcases spectator_layer_step sys D r F hdown hdiam (W ++ Qr) hQr_inv layer
          hlayer_sub hlayer_nodup with ⟨Qstep, hstep_len, hstep_prev, hstep_cur⟩
      refine ⟨Qr ++ Qstep, ?_, ?_⟩
      · have hpart := length_filter_lt_succ sys.card F r
        have hlen_app : (Qr ++ Qstep).length = Qr.length + Qstep.length := List.length_append
        have hmul : D * ((F.filter (fun S => decide (sys.card S < r))).length + layer.length) =
            D * (F.filter (fun S => decide (sys.card S < r))).length + D * layer.length :=
          Nat.mul_add D _ _
        rw [hlen_app, ← hpart, hmul]
        exact Nat.add_le_add hQr_len hstep_len
      · intro T hTF hTlt
        rw [← List.append_assoc]
        by_cases hlt : sys.card T < r
        · exact hstep_prev T hTF hlt
        · have heq : sys.card T = r := by omega
          have hmem : T ∈ layer := by
            simp only [layer, List.mem_filter, decide_eq_true_eq]
            exact ⟨hTF, heq⟩
          exact hstep_cur T hmem
  rcases hind R with ⟨Q, hQlen, hQinv⟩
  have hfilt_le : (F.filter (fun S => decide (sys.card S < R))).length ≤ F.length :=
    List.length_filter_le _ _
  exact ⟨Q, Nat.le_trans hQlen (Nat.mul_le_mul_left D hfilt_le),
    fun S hS => hQinv S hS (hF_bound S hS)⟩

end GeneralPuzzle
