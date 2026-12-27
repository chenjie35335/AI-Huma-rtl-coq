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
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
Import PrfEdge PrfHistory.
Module PrfWriter.
(* Histories include the source edge itself. A reset writes zero and
   supersedes all earlier producer events, including the initial PRF. *)
Definition newest r xs y := exists newer event older,
  xs = (newer ++ event :: older)%list /\
  Forall (fun s => port r s = None) newer /\ port r event = Some y.
Lemma witness start env snapshots j r :
  DutTrace.legal start env snapshots (S j) -> PrfEdge.certified r ->
  newest r (history snapshots (S j)) (replay r snapshots (S j)).
Proof.
  intros L C. induction j as [|j IH].
  - pose proof (proj2 (edge _ _ _ _ r L C) eq_refl) as V.
    exists [],(fst (snapshots O)),[]. unfold replay. cbn [history latest]. rewrite V. auto.
  - specialize (IH (DutEdge.previous _ _ _ _ L)).
    change (newest r (fst (snapshots (S j)) :: history snapshots (S j))
      (match port r (fst (snapshots (S j))) with Some v => v | None => replay r snapshots (S j) end)).
    destruct (port r (fst (snapshots (S j)))) as [v|] eqn:W.
    + exists [],(fst (snapshots (S j))),(history snapshots (S j)). auto.
    + destruct IH as (ns & s & os & Q & T & V).
      exists (fst (snapshots (S j)) :: ns),s,os. split;[now rewrite Q|].
      split;[constructor;assumption|exact V].
Qed.
Lemma unique r snapshots j y :
  newest r (history snapshots j) y -> replay r snapshots j = y.
Proof.
  intros (ns & s & os & Q & T & V). unfold replay. rewrite Q,latest_skip by exact T.
  cbn [latest]. rewrite V. reflexivity.
Qed.
Lemma tags prev i : (Z.to_nat (Prf.preg prev i) < List.length PrfUpdate.rows)%nat.
Proof.
  change (Z.to_nat (Prf.preg prev i) < 128)%nat.
  unfold Prf.preg. rewrite bitSlice_alt by lia. unfold bitSlice'.
  pose proof (Z.mod_pos_bound (word prev (Dest.row i) / 2^95) 128 ltac:(lia)) as B.
  change (Z.to_nat (word prev (Dest.row i) / 2^95 mod 128) < 128)%nat. lia.
Qed.
Local Opaque PrfUpdate.rows.
Definition produces (snapshots:nat->IFF) j i y :=
  let tag := Prf.preg (fst (snapshots j)) i in
  if tag =? 0 then 0 = y else
    exists r, nth_error PrfUpdate.rows (Z.to_nat tag) = Some r /\
      newest r (history snapshots (S j)) y.
Theorem exact_value start env snapshots j i y :
  DutTrace.legal start env snapshots (S j) ->
  (produces snapshots j i y <-> Prf.result (fst (snapshots j)) (fst (snapshots (S j))) i = y).
Proof.
  intro L. rewrite (PrfHistory.on_trace _ _ _ _ L i).
  unfold produces,PrfHistory.result,value_at.
  destruct (Prf.preg (fst (snapshots j)) i =? 0);[reflexivity|].
  pose proof (tags (fst (snapshots j)) i) as B.
  apply nth_error_Some in B.
  destruct (nth_error PrfUpdate.rows (Z.to_nat (Prf.preg (fst (snapshots j)) i))) as [r|] eqn:E;
    [|contradiction].
  pose proof (nth_error_map (fun c => replay c snapshots (S j))
    (Z.to_nat (Prf.preg (fst (snapshots j)) i)) PrfUpdate.rows) as V.
  rewrite E in V. rewrite (nth_error_nth _ _ 0 V). split.
  - intros (s & A & W). injection A as <-. exact (unique _ _ _ _ W).
  - intro Q. exists r. split;[reflexivity|]. rewrite <- Q.
    exact (witness _ _ _ _ r L (proj1 (Forall_forall _ _) PrfUpdate.checked _ (nth_error_In _ _ E))).
Qed.
End PrfWriter.
