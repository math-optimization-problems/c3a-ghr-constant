module

public import SumDiffUpperBound.EntropyAndTransfer
public import SumDiffUpperBound.CertificateVerifier
public import SumDiffUpperBound.CertDataAll0
public import SumDiffUpperBound.CertDataShared
public import SumDiffUpperBound.CertDataTF0Ub
public import SumDiffUpperBound.CertDataTF0Proof


@[expose] public section

namespace C3aGHR

namespace CertData

open scoped Pointwise

open CertChecker

def cutTF0UbRows : List (UbRow) := cutTF0UbRows_p0 ++ cutTF0UbRows_p1 ++ cutTF0UbRows_p2
def cutTF0 : CutCert := {
  allowDiv2 := true
  subs := cutTF0Subs
  anchorWits := stdAnchorWits
  yAnc := [99999934,-21994885,-44330774,-426257,100000000,0,27422532,-62460926,-6052856,8951406,15686275,0]
  rhsS := 175703325
  ubRows := cutTF0UbRows
  eqRows := cutTF0EqRows
  drops := [(12,103580563),(18,1),(22,5),(23,5),(27,1),(53,1),(58,1),(82,1),(128,7),(176,1),(194,1),(196,4),(197,1)]
  absorbs := [(16,1),(32,1),(37,1),(41,1),(47,1),(50,4),(51,4),(52,1),(59,1),(60,9),(72,1),(89,1),(112,1),(137,1),(140,1),(142,1),(143,1),(165,1),(166,1)]
}

theorem cutTF0_h2 : checkAnchors cutTF0.allowDiv2 cutTF0.subs cutTF0.anchorWits = true := rfl
theorem cutTF0_ub0 : cutTF0UbRows_p0.all (checkUbRow cutTF0.allowDiv2 cutTF0.subs) = true := rfl
theorem cutTF0_ub1 : cutTF0UbRows_p1.all (checkUbRow cutTF0.allowDiv2 cutTF0.subs) = true := rfl
theorem cutTF0_ub2 : cutTF0UbRows_p2.all (checkUbRow cutTF0.allowDiv2 cutTF0.subs) = true := rfl
theorem cutTF0_rhs2 : (cutTF0UbRows_p2.map ubRowRhs).sum = 0 := rfl
theorem cutTF0_eq0 : cutTF0EqRows_p0.all (checkEqRow cutTF0.allowDiv2 cutTF0.subs) = true := rfl
theorem cutTF0_eq1 : cutTF0EqRows_p1.all (checkEqRow cutTF0.allowDiv2 cutTF0.subs) = true := rfl
theorem cutTF0_eq2 : cutTF0EqRows_p2.all (checkEqRow cutTF0.allowDiv2 cutTF0.subs) = true := rfl
theorem cutTF0_eq3 : cutTF0EqRows_p3.all (checkEqRow cutTF0.allowDiv2 cutTF0.subs) = true := rfl
def cutTF0_tub2 : NonShannon.PagedLinForm := ⟨[(0, [(0, (-4631998)), (1, 4774084), (2, 1705031), (8, 852515), (9, 8525149), (10, (-2898551)), (12, 6649617), (13, 1449275), (14, 6052856), (15, 4774084), (17, 1108269), (20, 2898551), (21, 3751066), (22, 6734872), (23, 3836322), (25, 2301790), (29, 852515), (31, 1875533)]), (1, [(37, 426257), (40, (-1875533)), (41, (-937766)), (45, (-852515)), (46, (-4859335)), (47, (-1705031)), (48, (-1449275)), (50, (-2983806)), (51, (-2983806)), (52, (-852516)), (53, 1), (54, (-1875533)), (55, (-1875533)), (56, 1875533), (57, 4859335), (58, (-1875533)), (59, (-5626599)), (60, (-6820128)), (61, (-1875533)), (62, 2898551), (63, (-5200341))]), (2, [(65, 1875533), (66, 1449275), (68, 1875533), (70, (-4774084)), (71, (-12276215)), (72, (-852515)), (73, (-2898551)), (75, 4774084), (77, (-5200341)), (78, (-1875533)), (80, 1875533), (82, 13725491), (85, 1875533), (86, (-426257)), (88, (-3751066)), (91, 511509), (93, (-426257)), (94, 682012)]), (3, [(98, (-3751066)), (99, 2898551), (102, (-4859335)), (103, 1449275), (111, (-852515)), (112, (-3751066)), (113, 852515), (114, (-852515)), (124, (-1875533)), (127, (-8098892))]), (4, [(128, 3069061), (129, 255754), (132, 4774084), (133, 3751066), (135, (-6223359)), (136, (-1875533)), (137, (-9548168)), (138, (-1023018)), (139, 8525149), (140, (-3751066)), (142, (-994602)), (143, 1903949), (145, (-4774084)), (150, (-4518329)), (153, (-2898551)), (154, 5200341), (156, (-1875533)), (157, (-1449275)), (159, (-8525149))]), (5, [(160, (-1875533)), (161, (-1875533)), (162, (-11849958)), (163, (-3751066)), (165, (-2898551)), (166, (-10826940)), (168, 3751066), (170, (-682012)), (171, 341006), (172, (-682012)), (174, (-852515)), (176, 5626599), (179, 4859335), (180, (-1449275)), (182, (-8525149)), (183, 1449275), (191, 3751066)]), (6, [(193, (-8951407)), (194, 15174767), (196, 17021885), (197, 1790282), (200, (-4774084)), (203, 7075874), (206, 23785166)])]⟩
theorem cutTF0_hub_t2 : ((NonShannon.PagedLinForm.mergeAll 6 (cutTF0UbRows_p2.map ubRowTree)).merge (formNeg cutTF0_tub2)).allZero = true := rfl
theorem cutTF0_tree_sum : ((((((cutTF0_tub0.merge cutTF0_tub1).merge cutTF0_tub2).merge (((cutTF0_teq0.merge cutTF0_teq1).merge cutTF0_teq2).merge cutTF0_teq3)).merge (NonShannon.PagedLinForm.mergeAll 8 (cutTF0.drops.map fun p => NonShannon.PagedLinForm.zero.add p.1 (-p.2)))).merge (NonShannon.PagedLinForm.mergeAll 8 (cutTF0.absorbs.map fun p => ((NonShannon.PagedLinForm.zero.add p.1 p.2).add 0 (-(2 * p.2))).add 6 (-p.2)))).merge (NonShannon.PagedLinForm.mergeAll 5 ((List.range 12).map fun k => match cutTF0.yAnc[k]? with | none => NonShannon.PagedLinForm.zero | some v => NonShannon.PagedLinForm.zero.add k (-v)))).allZero = true := rfl
theorem cutTF0_valid : CutValid cutTF0 := by
  refine ⟨rfl, cutTF0_h2, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · dsimp only [cutTF0, cutTF0UbRows]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨cutTF0_ub0, cutTF0_ub1⟩, cutTF0_ub2⟩
  · dsimp only [cutTF0, cutTF0EqRows]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨cutTF0_eq0, cutTF0_eq1⟩, cutTF0_eq2⟩, cutTF0_eq3⟩
  · dsimp only [cutTF0, cutTF0UbRows]
    simp only [List.map_append, List.sum_append]
    rw [cutTF0_rhs0, cutTF0_rhs1, cutTF0_rhs2]; rfl
  · intro hval
    have hsum0 := NonShannon.PagedLinForm.eval_allZero _ hval cutTF0_tree_sum
    simp only [NonShannon.PagedLinForm.eval_merge] at hsum0 ⊢
    have hub_eq : (NonShannon.PagedLinForm.mergeAll 9 (cutTF0.ubRows.map ubRowTree)).eval hval = cutTF0_tub0.eval hval + cutTF0_tub1.eval hval + cutTF0_tub2.eval hval := by
      dsimp only [cutTF0, cutTF0UbRows]
      simp only [List.map_append]
      rw [mergeAll_eval_append _ 6 6]
      rw [mergeAll_eval_append _ 6 6]
      rw [eval_eq_of_merge_neg_allZero _ _ cutTF0_hub_t0 hval]
      rw [eval_eq_of_merge_neg_allZero _ _ cutTF0_hub_t1 hval]
      rw [eval_eq_of_merge_neg_allZero _ _ cutTF0_hub_t2 hval]
    have heq_eq : (NonShannon.PagedLinForm.mergeAll 9 (cutTF0.eqRows.map eqRowTree)).eval hval = cutTF0_teq0.eval hval + cutTF0_teq1.eval hval + cutTF0_teq2.eval hval + cutTF0_teq3.eval hval := by
      dsimp only [cutTF0, cutTF0EqRows]
      simp only [List.map_append]
      rw [mergeAll_eval_append _ 6 6]
      rw [mergeAll_eval_append _ 6 6]
      rw [mergeAll_eval_append _ 6 6]
      rw [eval_eq_of_merge_neg_allZero _ _ cutTF0_heq_t0 hval]
      rw [eval_eq_of_merge_neg_allZero _ _ cutTF0_heq_t1 hval]
      rw [eval_eq_of_merge_neg_allZero _ _ cutTF0_heq_t2 hval]
      rw [eval_eq_of_merge_neg_allZero _ _ cutTF0_heq_t3 hval]
    rw [hub_eq, heq_eq]; exact hsum0

def masterAllAbelian : MasterCert := {
  allowDiv2 := false
  denomSub := 100000000
  P_int := 9999999933660430
  Q_int := 14389644937245276
  cuts := [cutAll0, cutShared1, cutShared2, cutShared3]
  rows := masterAllAbelianRows
  drops := masterAllAbelianDrops
  absorbs := masterAllAbelianAbsorbs
}

theorem masterAllAbelian_rows0 : masterAllAbelianRows_p0.all (checkMasterRow 4) = true := rfl
theorem masterAllAbelian_rhs0 : (masterAllAbelianRows_p0.map (masterRowRhs 100000000 [cutAll0, cutShared1, cutShared2, cutShared3])).sum = 0 := rfl
def masterAllAbelian_tr0 : NonShannon.PagedLinForm := ⟨[(0, [(0, 243349400000000), (2, 228715400000000), (3, 1153682500000000), (4, 196807700000000), (5, 32701400000000), (6, 16500000000), (7, 5872500000000), (8, 2839500000000), (9, (-8728500000000)), (10, 14781900000000)]), (1, [(33, (-228715400000000)), (34, (-1752096100000000)), (35, 579599700000000), (36, 293402200000000), (37, 166609200000000), (38, 83500000000000), (39, 42659500000000), (40, 37485100000000), (41, (-2956400000000))]), (2, [(65, (-643001500000000)), (66, (-250315300000000)), (67, (-121300200000000)), (68, (-67380000000000)), (69, (-34243400000000)), (70, (-17481700000000)), (71, (-40053100000000)), (72, 14222100000000)]), (3, [(97, 100000000), (98, (-100000000)), (100, (-199680200000000)), (101, (-119200600000000)), (102, (-32349100000000)), (103, (-52095200000000))]), (4, [(130, (-182558600000000)), (131, 144534600000000), (132, 85294300000000), (133, 34917100000000), (134, 26047600000000)]), (5, [(161, 365117100000000)])]⟩
theorem masterAllAbelian_htr0 : ((NonShannon.PagedLinForm.mergeAll 6 (masterAllAbelianRows_p0.map (masterRowTree 100000000 [cutAll0, cutShared1, cutShared2, cutShared3]))).merge (formNeg masterAllAbelian_tr0)).allZero = true := rfl
theorem masterAllAbelian_rows1 : masterAllAbelianRows_p1.all (checkMasterRow 4) = true := rfl
theorem masterAllAbelian_rhs1 : (masterAllAbelianRows_p1.map (masterRowRhs 100000000 [cutAll0, cutShared1, cutShared2, cutShared3])).sum = 0 := rfl
def masterAllAbelian_tr1 : NonShannon.PagedLinForm := ⟨[(3, [(100, 199680200000000), (101, 119200600000000), (102, 71854800000000), (103, 49250800000000)]), (4, [(130, 182558500000000), (131, (-144534600000000)), (132, (-85294300000000)), (133, (-48823100000000)), (134, (-26047600000000))]), (5, [(161, (-365117000000000)), (164, (-100000000))]), (6, [(195, 100000000), (196, (-832900000000)), (197, 462800000000)]), (7, [(227, 1285400000000), (228, (-744500000000)), (230, 181100000000), (233, (-362200000000))]), (8, [(258, (-94864000000000)), (259, 281700000000), (264, 181100000000)]), (9, [(289, 141683200000000)])]⟩
theorem masterAllAbelian_htr1 : ((NonShannon.PagedLinForm.mergeAll 6 (masterAllAbelianRows_p1.map (masterRowTree 100000000 [cutAll0, cutShared1, cutShared2, cutShared3]))).merge (formNeg masterAllAbelian_tr1)).allZero = true := rfl
theorem masterAllAbelian_rows2 : masterAllAbelianRows_p2.all (checkMasterRow 4) = true := rfl
theorem masterAllAbelian_rhs2 : (masterAllAbelianRows_p2.map (masterRowRhs 100000000 [cutAll0, cutShared1, cutShared2, cutShared3])).sum = 0 := rfl
def masterAllAbelian_tr2 : NonShannon.PagedLinForm := ⟨[(7, [(229, 362200000000), (230, (-181100000000)), (233, 362200000000)]), (8, [(259, 48887200000000), (260, 2309700000000), (264, (-181100000000))]), (9, [(290, (-48887200000000)), (291, (-2022700000000)), (292, 563600000000), (293, (-198400000000))]), (10, [(322, (-973800000000)), (323, (-40600000000))]), (11, [(354, (-100000000)), (355, 100000000)]), (12, [(385, 100000000), (386, (-100000000)), (387, (-100000000))]), (13, [(417, 100000000), (418, (-39400000000)), (419, (-39400000000))]), (14, [(449, 78800000000)])]⟩
theorem masterAllAbelian_htr2 : ((NonShannon.PagedLinForm.mergeAll 6 (masterAllAbelianRows_p2.map (masterRowTree 100000000 [cutAll0, cutShared1, cutShared2, cutShared3]))).merge (formNeg masterAllAbelian_tr2)).allZero = true := rfl
theorem masterAllAbelian_rows3 : masterAllAbelianRows_p3.all (checkMasterRow 4) = true := rfl
theorem masterAllAbelian_rhs3 : (masterAllAbelianRows_p3.map (masterRowRhs 100000000 [cutAll0, cutShared1, cutShared2, cutShared3])).sum = 14389623103800000 := rfl
def masterAllAbelian_tr3 : NonShannon.PagedLinForm := ⟨[(0, [(0, 9756650533660430), (2, (-228715373335828)), (3, (-1153682452677362)), (4, (-196807730400000)), (5, (-32701428000000)), (6, (-16466400000)), (7, (-5872586400000)), (8, (-2839514400000)), (9, 8728531200000), (10, (-14781924000000))]), (1, [(33, 228715204977362), (34, 1752095997800000), (35, (-579599652000000)), (36, (-293402165600000)), (37, (-166609284000000)), (38, (-83499909600000)), (39, (-42659381600000)), (40, (-37485113600000)), (41, 2956384800000)]), (2, [(65, 643001568000000), (66, 250315190400000), (67, 121300256000000), (68, 67380086400000), (69, 34243334400000), (70, 17481622400000), (71, 40053195200000), (72, (-14222088000000))]), (3, [(102, (-39505800000000)), (103, 2844417600000)]), (4, [(133, 13906041600000)]), (6, [(196, 833004000000), (197, (-462780000000))]), (7, [(227, (-1285500000000)), (228, 744444000000), (229, (-362160000000))]), (8, [(258, 94863957600000), (259, (-49168866400000)), (260, (-2309760000000))]), (9, [(289, (-141683182400000)), (290, 48887210400000), (291, 2022696800000), (292, (-563500000000)), (293, 198352000000)]), (10, [(321, 800000), (322, 973824800000), (323, 40572000000)]), (13, [(418, 39400000000), (419, 39400000000)]), (14, [(449, (-78800000000))])]⟩
theorem masterAllAbelian_htr3 : ((NonShannon.PagedLinForm.mergeAll 6 (masterAllAbelianRows_p3.map (masterRowTree 100000000 [cutAll0, cutShared1, cutShared2, cutShared3]))).merge (formNeg masterAllAbelian_tr3)).allZero = true := rfl
theorem masterAllAbelian_abs_rhs : (masterAllAbelianAbsorbs.map fun t => t.2.2 * Int.ofNat (t.1 + t.2.1)).sum = 21833445276 := rfl
theorem masterAllAbelian_tree_sum : ((((((masterAllAbelian_tr0.merge masterAllAbelian_tr1).merge masterAllAbelian_tr2).merge masterAllAbelian_tr3).merge (NonShannon.PagedLinForm.mergeAll 7 (masterAllAbelian.drops.map fun t => addGrid10 NonShannon.PagedLinForm.zero (gridSlot t.1 t.2.1) (-t.2.2)))).merge (NonShannon.PagedLinForm.mergeAll 7 (masterAllAbelian.absorbs.map fun t => addGrid10 NonShannon.PagedLinForm.zero (gridSlot t.1 t.2.1) t.2.2))).merge (NonShannon.PagedLinForm.zero.add 0 (-masterAllAbelian.P_int))).allZero = true := rfl
theorem masterAllAbelian_valid : MasterValid masterAllAbelian := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · dsimp only [masterAllAbelian, masterAllAbelianRows]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨masterAllAbelian_rows0, masterAllAbelian_rows1⟩, masterAllAbelian_rows2⟩, masterAllAbelian_rows3⟩
  · dsimp only [masterAllAbelian, masterAllAbelianRows]
    simp only [List.map_append, List.sum_append]
    rw [masterAllAbelian_rhs0, masterAllAbelian_rhs1, masterAllAbelian_rhs2, masterAllAbelian_rhs3, masterAllAbelian_abs_rhs]; rfl
  · intro f
    have hsum0 := NonShannon.PagedLinForm.eval_allZero _ f masterAllAbelian_tree_sum
    simp only [NonShannon.PagedLinForm.eval_merge] at hsum0 ⊢
    have hrows_eq : (NonShannon.PagedLinForm.mergeAll 8 (masterAllAbelian.rows.map (masterRowTree masterAllAbelian.denomSub masterAllAbelian.cuts))).eval f = masterAllAbelian_tr0.eval f + masterAllAbelian_tr1.eval f + masterAllAbelian_tr2.eval f + masterAllAbelian_tr3.eval f := by
      dsimp only [masterAllAbelian, masterAllAbelianRows]
      simp only [List.map_append]
      rw [mergeAll_eval_append _ 6 6]
      rw [mergeAll_eval_append _ 6 6]
      rw [mergeAll_eval_append _ 6 6]
      rw [eval_eq_of_merge_neg_allZero _ _ masterAllAbelian_htr0 f]
      rw [eval_eq_of_merge_neg_allZero _ _ masterAllAbelian_htr1 f]
      rw [eval_eq_of_merge_neg_allZero _ _ masterAllAbelian_htr2 f]
      rw [eval_eq_of_merge_neg_allZero _ _ masterAllAbelian_htr3 f]
    rw [hrows_eq]; exact hsum0

def masterTwoTorsionFree : MasterCert := {
  allowDiv2 := true
  denomSub := 100000000
  P_int := 10000000081963388
  Q_int := 14375368942521520
  cuts := [cutTF0, cutShared1TF, cutShared2TF, cutShared3TF]
  rows := masterTwoTorsionFreeRows
  drops := masterTwoTorsionFreeDrops
  absorbs := masterTwoTorsionFreeAbsorbs
}

theorem masterTwoTorsionFree_valid : MasterValid masterTwoTorsionFree := MasterValid.of_verifyMasterGrid rfl


theorem all_abelian_pair_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) :
    ((X - Y).card : ℝ) ≤
      ((X + Y).card : ℝ) ^ ((7194822468622638 : ℝ) / (4999999966830215 : ℝ)) := by
  have hcuts : ∀ c ∈ masterAllAbelian.cuts, CutValid c := by
    intro c hc
    simp only [masterAllAbelian, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact cutAll0_valid
    · exact cutShared1_valid
    · exact cutShared2_valid
    · exact cutShared3_valid
  have hraw := pair_bound_of_masterCert masterAllAbelian masterAllAbelian_valid hcuts
    (fun h => by cases h) (by norm_num [masterAllAbelian]) X Y
  have hrat : (masterAllAbelian.Q_int : ℝ) / (masterAllAbelian.P_int : ℝ) =
      (7194822468622638 : ℝ) / (4999999966830215 : ℝ) := by
    norm_num [masterAllAbelian]
  rwa [hrat] at hraw

theorem two_torsion_free_pair_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (h2tf : TwoTorsionFree G) (X Y : Finset G) :
    ((X - Y).card : ℝ) ≤
      ((X + Y).card : ℝ) ^ ((3593842235630380 : ℝ) / (2500000020490847 : ℝ)) := by
  have hcuts : ∀ c ∈ masterTwoTorsionFree.cuts, CutValid c := by
    intro c hc
    simp only [masterTwoTorsionFree, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact cutTF0_valid
    · exact cutShared1TF_valid
    · exact cutShared2TF_valid
    · exact cutShared3TF_valid
  have hraw := pair_bound_of_masterCert masterTwoTorsionFree masterTwoTorsionFree_valid hcuts
    (fun _ => h2tf) (by norm_num [masterTwoTorsionFree]) X Y
  have hrat : (masterTwoTorsionFree.Q_int : ℝ) / (masterTwoTorsionFree.P_int : ℝ) =
      (3593842235630380 : ℝ) / (2500000020490847 : ℝ) := by
    norm_num [masterTwoTorsionFree]
  rwa [hrat] at hraw

end CertData

end C3aGHR
