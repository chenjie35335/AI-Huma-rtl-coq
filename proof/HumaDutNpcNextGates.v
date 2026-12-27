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
From Huma Require Import HumaDutNpcNextExpect HumaDutWbRobMask HumaDutWbRobKeep
 HumaDutWbRobStep HumaDutWbRobPending HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextOrigin HumaDutNpcNextCarry HumaDutNpcNextLife
 HumaDutNpcNextLowTable HumaDutNpcNextOther HumaDutNpcNextPorts HumaDutWbRobLine.
Module NpcNextGates.
Import NpcNextCarry ReadZero.
Definition of_row t := gates (WbRobRest.suffix t).
Definition early t := firstn 3 (of_row t).
Definition late t := skipn 3 (of_row t).
Definition unconditional (s:NpcNextOther.path) :=
  match NpcNextOther.ctrl s with None => true | Some _ => false end.
Definition memories p :=
  map (fun s => id (NpcNextOther.pulse s))
    (filter unconditional (skipn 10 (NpcNextOther.nodes p))).
Definition branches r :=
  let b := NpcNextCapture.branches r in
  [id (NpcNextStage.pulse (NpcNextStage.first b));
   id (NpcNextStage.pulse (NpcNextStage.last b))].
Lemma tables :
  map early WbRobEdge.tails = map memories NpcNextLowTable.table /\
  map late WbRobEdge.tails = map branches NpcNextTable.table.
Proof. vm_compute. split;reflexivity. Qed.
Lemma entry (A B X:Type) (f:A->X) (g:B->X) xs ys n x y :
  map f xs = map g ys -> nth_error xs n = Some x -> nth_error ys n = Some y -> f x = g y.
Proof.
  intros E X0 Y. pose proof (f_equal (fun zs => nth_error zs n) E) as T.
  cbn beta in T. rewrite !nth_error_map,X0,Y in T. injection T. trivial.
Qed.
Lemma sta st p :
  Forall (NpcNextOther.blocked st) (NpcNextOther.nodes p) -> silent st (memories p).
Proof.
  intro A. apply Forall_forall. intros k I.
  apply in_map_iff in I as [s [<- P]]. apply filter_In in P as [M S].
  assert (J:In s (NpcNextOther.nodes p)).
  { rewrite <- (firstn_skipn 10 (NpcNextOther.nodes p)). apply in_or_app. now right. }
  pose proof (proj1 (Forall_forall _ _) A _ J) as T.
  unfold NpcNextOther.blocked in T. unfold unconditional in S.
  destruct (NpcNextOther.ctrl s);[discriminate|]. now rewrite andb_true_r in T.
Qed.
Lemma bru d st n r :
  observed d st -> (n<128)%nat -> NpcNextCapture.valid n r ->
  NpcNextPort.hit st false (Z.of_nat n) = false ->
  NpcNextPort.hit st true (Z.of_nat n) = false ->
  silent st (branches r).
Proof.
  intros H N [[_ [[A _] [B _]]] _] F T.
  pose proof (NpcNextPort.select d st H _ _ _ A ltac:(lia)) as P.
  pose proof (NpcNextPort.select d st H _ _ _ B ltac:(lia)) as Q.
  rewrite F in P. rewrite T in Q.
  exact (Forall_cons _ (ReadRoute.bit_value _ _ _ _ P)
    (Forall_cons _ (ReadRoute.bit_value _ _ _ _ Q) (Forall_nil _))).
Qed.
Theorem quiet d st n :
  observed d st -> (n<128)%nat ->
  NpcNextPort.hit st false (Z.of_nat n) = false ->
  NpcNextPort.hit st true (Z.of_nat n) = false ->
  NpcNextOrigin.lower st n = false ->
  silent st (of_row (WbRobEdge.entry n)).
Proof.
  intros H N F T X.
  destruct (NpcNextOrigin.idle _ _ F T X) as (_ & _ & p & D & G).
  destruct (NpcNextTable.lookup _ N) as [r [Y V]].
  assert (W:nth_error WbRobEdge.tails n = Some (WbRobEdge.entry n)).
  { exact (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N). }
  pose proof (entry _ _ _ _ _ _ _ _ _ _ (proj1 tables) W D) as A.
  pose proof (entry _ _ _ _ _ _ _ _ _ _ (proj2 tables) W Y) as B.
  rewrite <- (firstn_skipn 3 (of_row (WbRobEdge.entry n))).
  fold (early (WbRobEdge.entry n)) (late (WbRobEdge.entry n)).
  rewrite A,B. apply Forall_app. exact (conj (sta _ _ G) (bru _ _ _ _ H N V F T)).
Qed.
End NpcNextGates.
