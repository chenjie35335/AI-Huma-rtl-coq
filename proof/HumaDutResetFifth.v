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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore
  HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneBase HumaDutRobDoneOccupancy
  HumaDutRobDoneCapacity HumaDutRobDoneRoom HumaDutRobDoneTally HumaDutResetSafety
  HumaDutResetDispatch HumaDutResetRename HumaDutRobDoneLaunch.
From Huma Require Import HumaDutReadZero HumaDutExLoadAgCheck HumaDutNpcNextCache HumaDutStq.
From Huma Require Import HumaDutEdgeRetire HumaDutResetOffers HumaDutResetPipeTrace HumaDutStateNextAge HumaDutTrapNextReplay HumaDutTrapNext HumaDutContNextGate HumaDutSafety HumaDutRefinement.
Module ResetFifth.
Import Bus Frame NativeStore LoadLogic ResetSafety.
Theorem empty_fourth start env snapshots j :
 DutTrace.legal start env snapshots (S (S (S (S j)))) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 Done.count (fst (snapshots (S (S (S (S j))))))=0.
Proof.
 intros L R. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobCapacity.reset_value _ _ _ _ K) as [b B].
 rewrite (RobOccupancy.on_trace _ _ _ _ b L B).
 destruct b;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 pose (st:=fst (snapshots (S (S (S j))))). fold st in H |- *.
 assert (E:Done.count st=0) by exact (ResetOffers.empty_third _ _ _ _ K R).
 destruct (empty _ _ H E) as [N F].
 destruct (ResetPipe.empty_inputs _ _ _ _ L R) as [Y A]. fold st in Y,A.
 assert (T:flag st 57664=false) by (unfold flag;rewrite Y;reflexivity).
 pose proof (RobCapacity.on_trace _ _ _ _ K) as [V [Used _]].
 fold st in V,Used. rewrite (proj1 (RobCapacity.step _ _ H V)).
 unfold RobCapacity.next_count. rewrite F,T,E.
 pose proof (proj1 (RobRoom.tally_bound _ _ H 8 ltac:(lia))) as Le.
 pose proof (proj1 (RobTally.range (RobTally.take st) 8)) as G.
 unfold RobTally.offer in Le. rewrite A in Le.
 change (RobTally.tally (RobTally.take st) 8 <= 0) in Le.
 rewrite (RobTally.incoming _ _ H). lia.
Qed.
Section Replay.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let k:=S (S (S (S j))).
Hypotheses (L:DutTrace.legal start env s k) (R:DutTrace.signal (env j) reset_n_id 1 0).
Lemma harmless : TrapNextReplay.failure s k=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (empty _ _ H (empty_fourth _ _ _ _ L R))) as F.
 unfold TrapNextReplay.failure,TrapNext.xret_fault. rewrite F,andb_false_r. reflexivity.
Qed.
Theorem privilege : Safety.at_port (fst (s k)) 113.
Proof. apply (proj2 (TrapNextReplay.diagnostic _ _ _ _ L)). intros _. exact harmless. Qed.
Theorem remaining : DutTrace.safe (fst (s k)) <-> Safety.at_port (fst (s k)) 112.
Proof.
 split.
 - intro S0. exact (proj2 (proj1 (Safety.split_ports _ _ _ _ L) S0) 112%nat ltac:(unfold Safety.pending;lia)).
 - intro P. apply (proj2 (Safety.split_ports _ _ _ _ L)).
   split.
   { apply (PhysicalGuard.disabled _ _ _ _ L). intro A.
     pose proof (DutEdge.previous _ _ _ _ L) as D.
     destruct (Frame.at_edge _ _ _ _ D) as [d H].
     destruct (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as (_ & _ & V).
     exact (no_slot _ _ (proj1 (empty _ _ H (ResetOffers.empty_third _ _ _ _ D R))) V). }
   apply (proj2 (Refinement.diagnostics _ _ _ _ L)).
   pose (st:=fst (s k)).
   destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
   pose proof (empty_fourth _ _ _ _ L R) as Count.
   change (Done.count st=0) in Count.
   pose proof (proj1 (empty d st H Count)) as Z.
   assert (A:forall i,ContGate.active st i=true -> False).
   { intros i V. apply Z.eqb_eq in V. exact (no_slot _ i Z V). }
   split.
   + split.
     * intros i I [_ V]. exfalso. exact (no_slot _ i Z V).
     * intros i I _ V. destruct (V O ltac:(lia)) as (_ & _ & _ & B & _).
       change (0<Done.count st) in B. lia.
   + split.
     * intros _ V. contradiction (A _ V).
     * split.
       -- intros i I _ V. contradiction (A _ V).
       -- split;[exact (proj1 (StateNextAge.on_trace _ _ _ _ L) P)|intros _;exact harmless].
Qed.
End Replay.
Theorem disabled start env s j :
 DutTrace.legal start env s (S (S (S (S (S j))))) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 ~PhysicalGuard.active (fst (s (S (S (S (S (S j))))))).
Proof.
 intros L R A. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as (_ & _ & V).
 exact (no_slot _ _ (proj1 (empty _ _ H (empty_fourth _ _ _ _ P R))) V).
Qed.
End ResetFifth.
