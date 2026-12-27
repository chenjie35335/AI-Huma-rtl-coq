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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
From Huma Require Import HumaDutNpcNextControl HumaDutNpcNextBru HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextRead HumaDutNpcNextTable
  HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutNpcNextStage HumaDutNpcNextCapture
  HumaDutPrfEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcNextReplay HumaDutReadZero HumaDutWbRobRest HumaDutWbRobEdge
 HumaDutWbRobRetained HumaDutWbRobCapture HumaDutWbRobHistory HumaDutRobDoneProgress
 HumaDutSqNextReplay HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutRetire HumaDutInput.
Module NpcNextLife.
Definition a n := ReadZero.id (WbRobRest.alloc (WbRobEdge.entry n)).
Definition b r := ReadZero.id (NpcNextCapture.alloc r).
Definition c n := Stq.id (SqNextAlloc.fresh (SqNextAlloc.route (n mod 8) (n/8))).
Lemma compare :
  map a (seq 0 128) = map b NpcNextTable.table /\ map a (seq 0 128) = map c (seq 0 128).
Proof. vm_compute. split;reflexivity. Qed.
Lemma nth n : (n<128)%nat -> nth_error (seq 0 128) n = Some n.
Proof. intro N. rewrite nth_error_nth' with (d:=O) by (rewrite length_seq;lia). now rewrite seq_nth by lia. Qed.
Lemma elem (A B:Type) (f:A->Z) (g:B->Z) xs ys n x y :
  map f xs = map g ys -> nth_error xs n = Some x -> nth_error ys n = Some y -> f x = g y.
Proof.
  intros E X Y. pose proof (f_equal (fun zs => nth_error zs n) E) as T.
  cbn beta in T. rewrite !nth_error_map,X,Y in T. injection T. trivial.
Qed.
Lemma alloc n r : (n<128)%nat -> nth_error NpcNextTable.table n = Some r -> a n = b r.
Proof.
  intros N D. exact (elem _ _ _ _ _ _ _ _ _ (proj1 compare) (nth n N) D).
Qed.
Lemma preserved st n r :
  (n<128)%nat -> nth_error NpcNextTable.table n = Some r ->
  WbRobEdge.replaced st n = false -> NpcNextCapture.preserved st r.
Proof.
  intros N D. change (flag st (a n) = false -> flag st (b r) = false).
  now rewrite (alloc n r N D).
Qed.
Lemma fire st n :
  (n<128)%nat -> SqNextUpdate.fire st (SqNextAlloc.route (n mod 8) (n/8)) = WbRobEdge.replaced st n.
Proof.
  intro N. pose proof (elem _ _ _ _ _ _ _ _ _ (proj2 compare) (nth n N) (nth n N)) as Q.
  change (flag st (c n) = flag st (a n)). now rewrite Q.
Qed.
Lemma live start env snapshots j :
  DutTrace.legal start env snapshots j -> SqNextUpdate.running (fst (snapshots j)) = true ->
  NpcNextReplay.live env j.
Proof.
  intros L A. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (ReadZero.bool1 z Z) as [b ->].
  pose proof (Retire.reset_path _ _ b H (eq_trans (X _ _ _ Retire.reset_row) V)) as [_ T].
  unfold SqNextUpdate.running, flag,word in A. rewrite T in A.
  destruct b;[exact (conj Z V)|discriminate].
Qed.
Definition kind snapshots j n := fst (SqNextReplay.replay snapshots j (n mod 8) (n/8)).
Lemma uninterrupted snapshots n k j : (n<128)%nat ->
  WbRobRetained.unallocated snapshots k j n -> kind snapshots j n <> 0 ->
  forall m, (k<=m<j)%nat -> SqNextUpdate.running (fst (snapshots m)) = true.
Proof.
  intros N. induction j as [|j IH];intros U K m M; [lia|].
  unfold kind in K. cbn [SqNextReplay.replay] in K.
  destruct (SqNextUpdate.running (fst (snapshots j))) eqn:R;[|contradiction].
  rewrite (fire _ _ N), (U j ltac:(lia)) in K. cbn [fst] in K.
  destruct (Nat.eq_dec j m) as [->|D]; [exact R|].
  apply IH;[intros p P;apply U;lia| |lia].
  unfold kind. intro X. now rewrite X in K.
Qed.
Lemma active start env snapshots j i k :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let n := RobPhysical.index old i in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i = true ->
  WbRobRetained.unallocated snapshots k j n ->
  forall m, (k<=m<j)%nat -> NpcNextReplay.live env m.
Proof.
  intros L old n E C U m M.
  destruct (RobProgress.event _ _ _ _ _ L E) as [[[_ [_ [_ A]]] _] _].
  apply (live _ _ _ _ (NpcNextHistory.earlier _ _ _ _ m L ltac:(lia))).
  refine (uninterrupted _ _ _ _ (proj1 (A i ltac:(lia))) U _ m M).
  pose proof (proj1 (SqNextReplay.event _ _ _ _ _ L E)) as D.
  change (Npc.ty old i = kind snapshots j n) in D.
  intro K. change (kind snapshots j n = 0) in K. unfold Npc.ctl in C. rewrite D,K in C. discriminate.
Qed.
End NpcNextLife.
