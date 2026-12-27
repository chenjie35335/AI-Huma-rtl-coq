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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchReplay HumaDutMatchPipeEdge HumaDutMatchDecodeBus HumaDutMatchPath
  HumaDutMatchHistory HumaDutMatchWrite HumaDutMatchRoutes HumaDutMatchMux HumaDutMatchRead
  HumaDutMatchSource HumaDutChecker HumaDutPriority HumaDutLoadDecode HumaDutMatchFtqRead.
Import MatchReplay MatchPipeEdge MatchDecodeBus.
Module MatchRobPath.
Definition index r := Z.to_nat ((key (MatchDispatch.f1 r)-235506)/35).
Lemma index_correct r : In r MatchDispatch.dispatch ->
  (index r<8)%nat /\ row (index r)=r.
Proof.
  cbn [MatchDispatch.dispatch In]. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|H]]]]]]]];try contradiction;
    vm_compute;split;repeat constructor.
Qed.
Definition request env snapshots h k :=
  match MatchMux.chosen (at_cycle snapshots (S h)) (MatchPath.route k), rename_time env snapshots (S h) with
  | Some r, Some t => Some (t,index r)
  | _,_ => None
  end.
Definition read snapshots (p:option (nat*nat)) :=
  match p with Some (j,i) => queued (at_cycle snapshots j) i | None => cleared end.
Lemma selected k st r : MatchMux.chosen st (MatchPath.route k)=Some r ->
  (index r<8)%nat /\ row (index r)=r.
Proof.
  intro E. apply index_correct. apply in_rev.
  assert (I:In (MatchPath.route k) MatchRoutes.banks).
  { unfold MatchPath.route. apply nth_In. change (k mod 8 < 8)%nat. apply Nat.mod_upper_bound;lia. }
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [_ P].
  rewrite <- P. exact (MatchMux.selected _ _ _ E).
Qed.
Lemma packet start env snapshots h k :
  DutTrace.legal start env snapshots h ->
  input_packet snapshots h k = read snapshots (request env snapshots h k).
Proof.
  intro L. unfold input_packet,request.
  destruct (MatchMux.chosen _ _) as [r|] eqn:E;[|reflexivity].
  destruct (selected _ _ _ E) as [I B].
  pose proof (replay _ _ _ _ _ L I) as A. unfold in_key in A. rewrite B in A. rewrite A.
  destruct (rename_time env snapshots (S h));reflexivity.
Qed.
Fixpoint rob (env:nat->State) (snapshots:nat->IFF) j k r :=
  match j with
  | O => None
  | S h => match h with
    | O => None
    | S l =>
      let st:=at_cycle snapshots h in
      if flag st PhysicalGuard.running then
        if flag st (id (MatchWrite.enable r)) then request env snapshots l k else rob env snapshots h k r
      else None
    end
  end.
Lemma rob_exact start env snapshots j k r :
  DutTrace.legal start env snapshots j ->
  MatchReplay.trace snapshots j k r = fst (fst (read snapshots (rob env snapshots j k r))).
Proof.
  induction j as [|h IH];intro L;[reflexivity|]. destruct h as [|l];[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as P. specialize (IH P).
  cbn [MatchReplay.trace rob] in IH |- *.
  destruct (flag (at_cycle snapshots (S l)) PhysicalGuard.running);[|reflexivity].
  destruct (flag (at_cycle snapshots (S l)) (id (MatchWrite.enable r)));[|exact IH].
  rewrite (packet _ _ _ _ _ (DutEdge.previous _ _ _ _ P)). reflexivity.
Qed.
Definition retired env snapshots j i :=
  let k:=Z.to_nat (MatchRead.robid (at_cycle snapshots j) i) in
  match nth_error MatchHistory.rows k with
  | Some r=>rob env snapshots j k r
  | None=>None
  end.
Lemma exact_word start env snapshots j i : DutTrace.legal start env snapshots j ->
  dispatched snapshots j i = fst (fst (read snapshots (retired env snapshots j i))).
Proof.
  intro L. unfold dispatched,retired. destruct (nth_error MatchHistory.rows _);[now apply (rob_exact _ _ _ _ _ _ L)|reflexivity].
Qed.
Lemma decode_bounds env snapshots j t : decode_time env snapshots j = Some t -> (t<j)%nat.
Proof.
  induction j;cbn [decode_time];[discriminate|].
  destruct (powered _);[|discriminate]. destruct (take_decode _);intro E;
    [inversion E;lia|specialize (IHj E);lia].
Qed.
Lemma rename_bounds env snapshots j t : rename_time env snapshots j=Some t -> (S t<j)%nat.
Proof.
  induction j;cbn [rename_time];[discriminate|].
  destruct (powered _);[|discriminate]. destruct (take_rename _);intro E;
    [pose proof (decode_bounds _ _ _ _ E);lia|specialize (IHj E);lia].
Qed.
Lemma bounds env snapshots j i t l : retired env snapshots j i=Some (t,l) -> (l<8 /\ t+2<j)%nat.
Proof.
  unfold retired. set (k:=Z.to_nat _). destruct (nth_error _ _) as [r|];[|discriminate].
  clearbody k. induction j as [|h IH];[discriminate|]. destruct h as [|h];[discriminate|].
  cbn [rob] in IH |- *. destruct (flag (at_cycle snapshots (S h)) PhysicalGuard.running);[|discriminate].
  destruct (flag (at_cycle snapshots (S h)) (id (MatchWrite.enable r)));[|intro E;specialize (IH E);lia].
  unfold request. destruct (MatchMux.chosen _ _) as [s|] eqn:E;[|discriminate].
  destruct (rename_time _ _ _) as [u|] eqn:T;[|discriminate]. intro A. inversion A;subst.
  pose proof (selected _ _ _ E). pose proof (rename_bounds _ _ _ _ T). lia.
Qed.
Definition agreement env snapshots j i :=
  let st:=at_cycle snapshots (S j) in
  (flag st 206619=true \/ LoadDecode.accepted st=true) ->
  fst (fst (read snapshots (retired env snapshots j i))) =
    MatchSource.instruction (MatchSource.group env snapshots j i) (MatchFtqRead.lane (at_cycle snapshots j) i).
Theorem reduction start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev:=at_cycle snapshots j in let st:=at_cycle snapshots (S j) in
  let i:=Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  (PhysicalChecker.matching prev st i <-> agreement env snapshots j i).
Proof.
  intros L prev st i E.
  exact (iff_trans (MatchSource.reduce_match _ _ _ _ L E)
    ltac:(unfold MatchSource.matches,agreement;cbv zeta;
      rewrite (exact_word _ _ _ _ _ (DutEdge.previous _ _ _ _ L));reflexivity)).
Qed.
End MatchRobPath.
