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
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextGrant HumaDutStateNextMuxTree.
Module StateNextArray.
Import MatchTree MatchExtract.
(* Derive the packed order directly from the RTLIL expression, then
   cross-check every port against that order. *)
Fixpoint recover (e:RV.expr) : tree :=
  match e with
  | VExprId k => Field 7 (Tap k 7 None 863 (Z.to_nat (k-256082)))
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (recover l) (recover r)
  | _ => Zero 0 end.
Definition array := Eval vm_compute in
  match row_at cells 67 402 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    recover e
  | _ => Zero 0 end.
Lemma layout : well array.
Proof. apply (checked [863%nat]);vm_compute;reflexivity. Qed.
Lemma width : width_of_tree array=896.
Proof. reflexivity. Qed.
Definition slot j := match seek array (j*7) 7 with Some (k,_)=>k | None=>0 end.
Definition store := Eval vm_compute in map (fun j => slot (Z.of_nat j)) (seq 0 128).
Definition entry j := nth (Z.to_nat j) store 0.
Definition cell j := Tap (entry j) 7 None 863 (Z.to_nat (entry j-256082)).
Definition valid_cell rs n :=
  let j:=Z.of_nat n in
  match seek array (j*7) 7 with
  | Some (k,0) => (k =? entry j) && tap_ok rs 7 (cell j)
  | _ => false end.
Lemma certificate : forallb (valid_cell (pages [863%nat])) (seq 0 128) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fields j : 0<=j<128 -> seek array (j*7) 7=Some (entry j,0) /\ proper 7 (cell j).
Proof.
  intros B.
  pose proof (proj1 (forallb_forall _ _) certificate (Z.to_nat j) ltac:(apply in_seq;lia)) as V.
  unfold valid_cell in V. rewrite Z2Nat.id in V by lia.
  destruct (seek array (j*7) 7) as [[k [|h|h]]|];try discriminate.
  rewrite andb_true_iff,Z.eqb_eq in V. destruct V as [-> T].
  exact (conj eq_refl (valid _ _ _ T)).
Qed.
Definition data st j := word st (entry j).
Lemma read d st j : observed d st -> 0<=j<128 ->
  cut (contents st array) (j*7) 7 = data st j.
Proof.
  intros H B. destruct (fields _ B) as [S P].
  refine (full d st array (j*7) 7 (entry j) H layout ltac:(lia) ltac:(lia) _ S _).
  - rewrite width. lia.
  - exact (proj1 (good_tap d st H 7 _ ltac:(lia) P)).
Qed.
End StateNextArray.
