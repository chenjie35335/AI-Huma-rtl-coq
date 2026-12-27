From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextMap HumaDutStateNextPriority.
From Huma Require Import HumaDutStateNextChoose.
From Huma Require Import HumaDutStateNextMerge HumaDutStateNextBundlePins HumaDutReclaim.
Module CsrPathExtraRat.
Import StateNextMap StateNextStep StateNextPriority StateNextBundlePins.
Definition extra:=Path 32 256559
 [L 213439 218 684;L 213441 219 68;L 213443 219 473;L 213446 219 880;L 213448 220 303;L 213450 220 714;L 213452 221 151;L 213454 221 568]
 [L 213440 318 401;L 213442 318 402;L 213445 318 403;L 213447 318 404;L 213449 318 405;L 213451 318 406;L 213453 318 407;L 213455 318 408]
 (L 213457 323 254) (L 213458 325 516) (L 213459 330 76) (L 213460 323 255)
 [L 213461 335 143;L 213462 335 144;L 213464 335 145;L 213466 335 146;L 213468 335 147;L 213470 335 148;L 213473 335 149;L 213475 335 150]
 [L 213463 339 632;L 213465 343 468;L 213467 346 480;L 213469 348 570;L 213472 352 388;L 213474 355 528;L 213476 356 350]
 (tag_pin 32).
Definition verified x:=
  List.length (requests x) = 8%nat /\ arch x = 32 /\
  all (lane x) 8 /\
  drives (inverted x) 8 (VExprUniOp VUniNeg (RV.resize 8 (request x))) /\
  drives (incremented x) 8 (VExprBinOp VBinAdd (op (inverted x)) (RV.lit 8 1)) /\
  drives (lowest x) 8 (land (request x) (op (incremented x))) /\
  drives (active x) 1 (VExprUniOp VUniOr (request x)) /\
  all (combine_step x) 7 /\
  drives (result x) 7 (VExprCond (op (active x)) (op (combined x 7)) (node (oldtag x))).
Lemma checked:verified extra.
Proof. vm_compute;repeat constructor. Qed.
Definition hit st r i:=Reclaim.enabled st i && (Dest.dest st i=?r).
Definition winner st r:=find (hit st r) (newest 8).
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Lemma hit_ok i r:(i<8)%nat -> r=32 ->
 hit st r i=(pick st 1 (Dest.live i)=?1) && (Dest.dest st i=?r).
Proof. intros I _. unfold hit. rewrite <- (Reclaim.permission _ _ H _ I). reflexivity. Qed.
Lemma request_bit x i : verified x -> (i<8)%nat ->
  ev d st (op (atn (requests x) i)) = value 1 (reqbit (hit st (arch x)) i).
Proof.
  intros [_ [R [L _]]] I. destruct (use_all _ _ L _ I) as [C [A _]].
  assert (P : proper 6 (Dest.tag i) /\ proper 1 (Dest.live i))
    by (destruct (DestTrace.verified _ I) as [T [_ [U _]]];auto).
  destruct (good_tap _ _ H 6 _ ltac:(lia) (proj1 P)) as [X V].
  change (0<= Dest.dest st i < 2^6) in X.
  change (ev d st (tap_expr 6 (Dest.tag i)) = value 6 (Dest.dest st i)) in V.
  assert (T : ev d st (op (atn (compares x) i)) = value 1 (Z.b2z (Dest.dest st i =? arch x))).
  { apply (compute _ _ H _ _ _ _ _ _ C).
    unfold test,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite V.
    change (value 1 (Z.land ((Z.b2z (Dest.dest st i mod 2^6 =? arch x mod 2^6) mod 2) mod 2) 1) =
      value 1 (Z.b2z (Dest.dest st i =? arch x))).
    rewrite (Z.mod_small _ _ X), (Z.mod_small (arch x) (2^6) ltac:(lia)). destruct (_ =? _);reflexivity. }
  destruct (good_tap _ _ H 1 _ ltac:(lia) (proj2 P)) as [Y U].
  apply (compute _ _ H _ _ _ _ _ _ A). unfold reqbit. rewrite (hit_ok i _ I R).
  unfold land,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite U,T.
  destruct (bool1 _ Y) as [b ->]. destruct b, (Dest.dest st i =? arch x);reflexivity.
Qed.
End Gates.
Section Choice.
Variables d st:State.
Hypothesis H:observed d st.
Lemma request_value x : verified x ->
  ev d st (request x) = value 8 (req (hit st (arch x))).
Proof.
  intro V.
  assert (Eq : request x = Select.tree 1
    (op (atn (requests x) 0)) (op (atn (requests x) 1))
    (op (atn (requests x) 2)) (op (atn (requests x) 3))
    (op (atn (requests x) 4)) (op (atn (requests x) 5))
    (op (atn (requests x) 6)) (op (atn (requests x) 7))).
  { unfold request. pose proof (proj1 V) as N. revert N. generalize (requests x).
    intros l. do 8 (destruct l as [|? l];[discriminate|]). destruct l;[reflexivity|discriminate]. }
  rewrite Eq. unfold Select.tree,req,two.
  assert (P := request_bit _ _ H x).
  refine (evaluate_join d st 4 _ _ _ _ ltac:(lia) _ _);
   refine (evaluate_join d st 2 _ _ _ _ ltac:(lia) _ _);
   refine (evaluate_join d st 1 _ _ _ _ ltac:(lia) _ _);
   apply P;first [exact V|lia].
Qed.

Lemma choose z x : verified x -> ev d st (request x) = value 8 z -> 0<=z<256 ->
  ev d st (op (lowest x)) = value 8 (firstbit z) /\
  ev d st (op (active x)) = value 1 (Z.b2z (negb (z =? 0))).
Proof.
  intros [_ [_ [_ [Inv [Inc [Low [Any _]]]]]]] Q B.
  assert (I : ev d st (op (inverted x)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as T.
    unfold ev in *. cbn [evalExpr]. now rewrite T. }
  assert (A : ev d st (op (incremented x)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
  split.
  - apply (compute _ _ H _ _ _ _ _ _ Low).
    unfold ev,land,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q,A.
    change (value 8 (Z.land ((Z.land (z mod 256 mod 256) (inc z mod 256 mod 256)) mod 256 mod 256) (Z.ones 8)) =
            value 8 (firstbit z)).
    unfold firstbit,inc. rewrite Z.land_ones by lia. change (2^8) with 256.
    rewrite !Zmod_mod, (Z.mod_small _ _ B).
    replace 256 with (2^8) by reflexivity.
    rewrite <- Z.land_ones, <- Z.land_assoc, Z.land_ones by lia. now rewrite Zmod_mod.
  - apply (compute _ _ H _ _ _ _ _ _ Any).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
    change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
    rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity.
Qed.
End Choice.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variable x:path.
Hypothesis V:verified x.
Let w := winner st (arch x).
Lemma chosen i : (i<8)%nat ->
  good d st 7 (op (atn (masked x) i))
       (if use_slot w i then Prf.preg st (7-i) else 0).
Proof.
  intro I. pose proof V as [_ [_ [L [_ [_ [Lo _]]]]]].
  destruct (priority (hit st (arch x))) as [B [Act Bit]].
  destruct (choose _ _ H _ x V (request_value _ _ H _ V) B) as [Low _].
  apply (StateNextMerge.masked_pin _ _ H _ _ _ _ _ (proj2 (proj2 (use_all _ _ L i I)))).
  - exact (good_tap _ _ H 7 _ ltac:(lia) (proj1 (Prf.checked (7-i) ltac:(lia)))).
  - assert (P : proper 1 (sel x i)).
    { split;[exact (width_of _ _ _ Lo)|]. cbn [sel t offset size]. lia. }
    rewrite (proj2 (good_tap _ _ H 1 _ ltac:(lia) P)).
    unfold pick,sel,t. cbn [key offset]. unfold word.
    rewrite (WbBase.observed_pin d st _ _ _ Low). unfold w,winner. rewrite <- (Bit i I). reflexivity.
Qed.
Definition partial n :=
  match w with None => 0 | Some i => if Nat.leb (7-i) n then Prf.preg st i else 0 end.
Lemma win_bound i : w = Some i -> (i<8)%nat.
Proof. intro E. apply find_some in E as [T _]. cbn [newest In] in T. intuition lia. Qed.
Lemma aggregate n : (n<8)%nat ->
  good d st 7 (op (combined x n)) (partial n).
Proof.
  induction n as [|n IH];intro I.
  - pose proof (chosen 0 ltac:(lia)) as C. unfold partial. destruct w as [i|] eqn:E;[|exact C].
    pose proof (win_bound _ E). cbn [use_slot Nat.sub] in C.
    destruct (Nat.eq_dec i 7) as [->|N];[exact C|].
    rewrite (proj2 (Nat.eqb_neq _ _) N) in C.
    rewrite (proj2 (Nat.leb_gt (7-i) 0) ltac:(lia)). exact C.
  - pose proof V as [_ [_ [_ [_ [_ [_ [_ [Steps _]]]]]]]].
    specialize (IH ltac:(lia)). pose proof (chosen (S n) I) as C.
    assert (T : partial n + (if use_slot w (S n) then Prf.preg st (7-S n) else 0) = partial (S n) /\
       (partial n = 0 \/ (if use_slot w (S n) then Prf.preg st (7-S n) else 0) = 0)).
    { unfold partial,use_slot. destruct w as [i|] eqn:E;[|auto].
      pose proof (win_bound _ E).
      destruct (Nat.eqb i (7-S n)) eqn:K, (Nat.leb (7-i) n) eqn:A, (Nat.leb (7-i) (S n)) eqn:B;
        repeat match goal with
        | U:Nat.leb _ _ = true |- _ => apply Nat.leb_le in U
        | U:Nat.leb _ _ = false |- _ => apply Nat.leb_gt in U
        | U:Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in U
        | U:Nat.eqb _ _ = false |- _ => apply Nat.eqb_neq in U
        end; try lia; subst;auto. }
    rewrite <- (proj1 T). exact (StateNextMerge.merge_pin _ _ H _ _ _ _ _ (use_all _ _ Steps n ltac:(lia)) IH C (proj2 T)).
Qed.
Lemma next_tag p n : located p n (oldtag x) 7 ->
  word st (id (result x)) =
    match w with Some i => Prf.preg st i | None => word st (oldtag x) end.
Proof.
  intro T.
  pose proof (good_tap d st H 7 (Tap (oldtag x) 7 None p n) ltac:(lia) (conj T eq_refl)) as Old.
  destruct (priority (hit st (arch x))) as [B [Act Bit]].
  destruct (choose _ _ H _ x V (request_value _ _ H _ V) B) as [_ Active].
  rewrite Act in Active.
  pose proof V as [_ [_ [_ [_ [_ [_ [_ [_ Mux]]]]]]]].
  pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ (exists_hit w) _ _ Mux ltac:(lia) Active
     (aggregate 7 ltac:(lia)) Old) as [Bound Q].
  unfold word at 1. rewrite (WbBase.observed_pin d st _ _ _ Q).
  change ((if exists_hit w then partial 7 else word st (oldtag x)) =
    match w with Some i => Prf.preg st i | None=>word st (oldtag x) end).
  unfold partial. destruct w as [i|];[|reflexivity].
  rewrite (proj2 (Nat.leb_le (7-i) 7) ltac:(lia)). reflexivity.
Qed.
End Run.
Lemma arch d st:observed d st ->
 word st (id (tag_pin 32))=match winner st 32 with Some i=>Prf.preg st i | None=>word st 256559 end.
Proof. intro H. exact (next_tag _ _ H _ checked 863 477 ltac:(vm_compute;auto)). Qed.
End CsrPathExtraRat.
