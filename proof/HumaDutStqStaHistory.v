From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataStage HumaDutStqDataReg
  HumaDutStqStaRows HumaDutStqStaMux HumaDutStqStaStage HumaDutRetire HumaDutTvec
  HumaDutStqStaExec0 HumaDutStqStaExec1 HumaDutStqStaExec2.
Import StqDataRows StqDataStage StqStaRows StqStaStage.
From Huma Require Import HumaDutStqStaReg HumaDutStqDataHit.
Import StqStaReg.
From Huma Require Import HumaDutStqStaFields HumaDutStqHistory HumaDutStqStaTrMux.
Import StqStaReplay.
Module StqStaHistory.
Local Opaque StqUpdate.all StqStaRows.tab StqStaTrMux.translated.
Definition mode env (snapshots:nat->IFF) k q :=
  let st:=fst (snapshots k) in let u:=port_at q in
  if flag_of st (alloc u) then Some (grab st (fresh u) 0 3)
  else option_map (fun p => replay env snapshots k p size mod 8) (winner env snapshots k q).
Definition physical env (snapshots:nat->IFF) k q :=
  let st:=fst (snapshots k) in
  if flag_of st (alloc (port_at q)) then Some 0
  else match StqStaTrMux.translated st q with
       | Some a => Some a
       | None => match winner env snapshots k q with Some _ => Some 0 | None => None end
       end.
Definition virtual env (snapshots:nat->IFF) k q :=
  let st:=fst (snapshots k) in
  if flag_of st (alloc (port_at q)) then Some 0
  else option_map (fun p => va env snapshots k p) (winner env snapshots k q).
Lemma route start env snapshots k q :
  DutTrace.legal start env snapshots k ->
  StqStaMux.winner (fst (snapshots k)) q = option_map source (winner env snapshots k q).
Proof.
  intro L. unfold winner,StqStaMux.winner.
  pose proof (proj1 (values _ _ _ _ q p0 L (or_introl eq_refl))) as X.
  pose proof (proj1 (values _ _ _ _ q p1 L (or_intror (or_introl eq_refl)))) as Y.
  pose proof (proj1 (values _ _ _ _ q p2 L (or_intror (or_intror (or_introl eq_refl))))) as Z.
  cbn [source p0 p1 p2] in X,Y,Z. rewrite X,Y,Z.
  destruct (hit env snapshots k q p2),(hit env snapshots k q p1),(hit env snapshots k q p0);reflexivity.
Qed.
Lemma chosen env snapshots k q p : winner env snapshots k q = Some p -> member_port p.
Proof.
  unfold winner. destruct (hit env snapshots k q p2),(hit env snapshots k q p1),(hit env snapshots k q p0);
    try discriminate;injection 1 as <-;unfold member_port;cbn [In];auto.
Qed.
Definition virtual_in st t :=
  if flag_of st (alloc t) then Some 0
  else if flag_of st (sta t) then Some (grab st (sta_payload t) 11 32) else None.
Lemma writes start env snapshots k q :
  DutTrace.legal start env snapshots k -> 0<=q<64 ->
  let st:=fst (snapshots k) in let u:=port_at q in
  func_in st u = mode env snapshots k q /\
  pa_in st u = physical env snapshots k q /\
  virtual_in st u = virtual env snapshots k q.
Proof.
  intros L Q st u. subst st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (StqStaMux.execute _ _ H _ Q) as [A B].
  pose proof (StqStaTrMux.exec _ _ H _ Q) as C.
  pose proof (route _ _ _ _ q L) as D.
  unfold func_in,mode,pa_in,physical,virtual_in,virtual. cbv zeta. fold u.
  fold u in A,B,C,D. destruct (flag_of (fst (snapshots k)) (alloc u));[repeat split|].
  rewrite A,<- C. unfold StqStaMux.active,StqStaMux.packet in *.
  rewrite D in B. rewrite D. unfold grab. rewrite B.
  destruct (winner env snapshots k q) as [p|] eqn:T;cbn [option_map].
  - destruct (values _ _ _ _ q p L (chosen _ _ _ _ _ T)) as [_ [F V]].
    rewrite StqStaMux.info,StqStaMux.address,F,V.
    unfold va. rewrite Z.mod_mod by lia. destruct (flag_of (fst (snapshots k)) (response u));repeat split.
  - destruct (flag_of (fst (snapshots k)) (response u));repeat split.
Qed.
Fixpoint follow (snapshots:nat->IFF) j q delta n (put:nat -> option Z) :=
  match j with
  | O => ff (fst (snapshots O)) q delta n
  | S k => update_value (option_map (fun x => x mod 2^n) (put k))
               (follow snapshots k q delta n put)
  end.
Definition pa env snapshots j q := follow snapshots j q 12 32 (fun k=> physical env snapshots k q).
Definition func env snapshots j q := follow snapshots j q 6 2 (fun k=> mode env snapshots k q).
Definition addr env snapshots j q := follow snapshots j q 22 32 (fun k=> virtual env snapshots k q).
Theorem history start env snapshots j q :
  DutTrace.legal start env snapshots j -> 0<=q<64 ->
  StqHistory.replayed snapshots j q 12 32 pa_in = pa env snapshots j q /\
  StqHistory.replayed snapshots j q 6 2 func_in = func env snapshots j q /\
  StqHistory.replayed snapshots j q 22 32 virtual_in = addr env snapshots j q.
Proof.
  intros L Q. unfold pa,func,addr. induction j as [|j IH];[repeat split|].
  pose proof (DutEdge.previous _ _ _ _ L) as T. destruct (IH T) as [P [F V]].
  destruct (writes _ _ _ _ _ T Q) as [A [B C]].
  rewrite !StqHistory.unfold_step. unfold StqHistory.event. rewrite P,F,V. cbn [follow]. rewrite <- A,<- B,<- C. repeat split.
Qed.
End StqStaHistory.
