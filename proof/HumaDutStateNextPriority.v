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
From Huma Require Import HumaGpr HumaDutStateNextMap.
Local Open Scope Z_scope.
Module StateNextPriority.
Import StateNextMap StateNextCondition StateNextStep.
Definition reqbit (f:nat->bool) i := Z.b2z (f i).
Definition two f i := both 1 (reqbit f i) (reqbit f (S i)).
Definition req f := both 4 (both 2 (two f 0%nat) (two f 2%nat))
                          (both 2 (two f 4%nat) (two f 6%nat)).
Definition inc z := (255-z+1) mod 256.
Definition firstbit z := Z.land z (inc z).
Definition exists_hit (w:option nat) := match w with None=>false|Some _=>true end.
Definition use_slot (w:option nat) (i:nat) :=
  match w with None=>false | Some n=> Nat.eqb n (7-i) end.
Definition check (bs:list bool) :=
  let f i := nth i bs false in let z := req f in let w := find f (newest 8) in
  ((0 <=? z) && (z <? 256)) &&
  Bool.eqb (negb (z =? 0)) (exists_hit w) &&
  forallb (fun i => let n := Z.of_nat i in
      bitSlice (firstbit z) n (n+1) =? Z.b2z (use_slot w i)) (seq 0 8).
Lemma table : check_masks 8 check = true.
Proof. vm_compute; reflexivity. Qed.
Lemma priority f :
  let z := req f in let w := find f (newest 8) in
  0 <= z < 256 /\ negb (z =? 0) = exists_hit w /\
  forall i, (i<8)%nat -> bitSlice (firstbit z) (Z.of_nat i) (Z.of_nat i+1) = Z.b2z (use_slot w i).
Proof.
  pose proof (check_masks_spec _ _ table (map f (seq 0 8)) eq_refl) as T.
  unfold check in T. cbv zeta in T |- *.
  rewrite !andb_true_iff, Z.leb_le,Z.ltb_lt,Bool.eqb_true_iff,forallb_forall in T.
  destruct T as [[A B] C]. split;[exact A|]. split;[exact B|].
  intros i I. apply Z.eqb_eq. exact (C i (proj2 (in_seq 8 0 i) ltac:(lia))).
Qed.

Section Run.
Variables d st:State.
Hypothesis H : observed d st.
Lemma hit_ok i r : (i<8)%nat -> 0<r<32 ->
  hit st r i = (pick st 1 (Dest.live i) =? 1) && (Dest.dest st i =? r).
Proof.
  intros I R. unfold hit,Dest.write.
  change (((pick st 1 (Dest.live i) =? 1) && negb (Dest.dest st i =? 0) &&
    (Dest.dest st i <? 32) && (Dest.dest st i mod 32 =? r)) = ((pick st 1 (Dest.live i) =? 1) && (Dest.dest st i =? r))).
  pose proof (proj1 (DestTrace.verified _ I)) as P.
  assert (D : 0 <= Dest.dest st i < 64) by exact (proj1 (good_tap _ _ H 6 _ ltac:(lia) P)).
  generalize (pick st 1 (Dest.live i) =? 1). revert D. generalize (Dest.dest st i) as a.
  intros a D b. destruct (a =? r) eqn:E.
  - apply Z.eqb_eq in E. subst. rewrite Z.mod_small by lia.
    rewrite Z.eqb_refl, (proj2 (Z.eqb_neq r 0) ltac:(lia)), (proj2 (Z.ltb_lt r 32) ltac:(lia)).
    destruct b;reflexivity.
  - destruct (a <? 32) eqn:K;[apply Z.ltb_lt in K;rewrite Z.mod_small,E by lia|];destruct b;now rewrite ?andb_false_r.
Qed.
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
End Run.
End StateNextPriority.
