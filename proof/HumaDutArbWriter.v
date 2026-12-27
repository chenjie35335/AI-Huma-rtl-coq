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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbEnable HumaDutArbTable.
Import PrfHistory.
Module ArbWriter.
Definition newest (put:State -> option Z) xs y := exists newer event older,
  xs = (newer ++ event :: older)%list /\
  Forall (fun s => put s = None) newer /\ put event = Some y.
Definition produces (snapshots:nat->IFF) j i y :=
  let a := Prf.preg (fst (snapshots j)) i in
  if a =? 0 then 0 = y else newest (fun s => write s a) (history snapshots (S j)) y.
Lemma transfer put get xs y :
  Forall (fun s => put s = get s) xs -> newest put xs y -> newest get xs y.
Proof.
  intros F (ns & s & os & E & N & W). exists ns,s,os. split;[exact E|].
  rewrite E in F. apply Forall_app in F as [P Q]. inversion Q;subst.
  split;[|congruence]. apply Forall_forall. intros v I.
  rewrite <- (proj1 (Forall_forall _ _) P v I). exact (proj1 (Forall_forall _ _) N v I).
Qed.
Local Opaque PrfUpdate.rows Arb.write.
Lemma trace start env snapshots j a r :
  DutTrace.legal start env snapshots j -> 0<=a<128 ->
  nth_error PrfUpdate.rows (Z.to_nat a) = Some r ->
  Forall (fun s => port r s = write s a) (history snapshots j).
Proof.
  intros L A T. destruct (ArbTable.circuit _ _ A T) as [ps U].
  pose proof (proj1 (Forall_forall _ _) PrfUpdate.checked _ (nth_error_In _ _ T)) as C.
  induction j as [|j IH];[constructor|].
  pose proof (DutEdge.previous _ _ _ _ L) as Q.
  destruct (Frame.at_edge _ _ _ _ Q) as [d H]. constructor;[|exact (IH Q)].
  exact (ArbEnable.exact_write d _ H _ _ _ A C U).
Qed.
Theorem equivalent start env snapshots j i y :
  DutTrace.legal start env snapshots (S j) ->
  (produces snapshots j i y <-> PrfWriter.produces snapshots j i y).
Proof.
  intro L. unfold produces,PrfWriter.produces.
  set (a:=Prf.preg (fst (snapshots j)) i). destruct (a =? 0);[reflexivity|].
  assert (A:0<=a<128).
  { unfold a,Prf.preg. rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
  pose proof (PrfWriter.tags (fst (snapshots j)) i) as B. fold a in B.
  apply nth_error_Some in B. destruct (nth_error PrfUpdate.rows (Z.to_nat a)) as [r|] eqn:T;[|contradiction].
  pose proof (trace _ _ _ _ _ _ L A T) as F. split.
  - intro W. exists r. split;[reflexivity|]. refine (transfer (fun s => write s a) (port r) _ _ _ W).
    apply Forall_forall. intros s I. symmetry. exact (proj1 (Forall_forall _ _) F _ I).
  - intros (q & E & W). injection E as <-. exact (transfer _ _ _ _ F W).
Qed.
End ArbWriter.
