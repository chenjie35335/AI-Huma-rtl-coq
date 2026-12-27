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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore HumaDutCsrIrq
 HumaDutReadRoute HumaDutRetire HumaDutEdge HumaDutEdgeRetire HumaDutPriority
 HumaDutIrqWindow HumaDutRobDoneBase HumaDutRobDoneGrant HumaDutRobDoneOccupancy
 HumaDutRefinement HumaDutSafety HumaDutMemReadyDone HumaDutTrapNextReplay
 HumaDutTrapNext HumaDutContNextGate HumaDutMatchDiagJoint.
Local Open Scope Z_scope.
From Huma Require Import HumaDutResetSafety HumaDutResetWindow HumaDutResetOffers HumaDutStateNextAge.
Module ResetFourth.
Import Bus Frame NativeStore LoadLogic ResetSafety.
Section Replay.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let k:=S (S (S j)).
Hypotheses (L:DutTrace.legal start env s k) (R:DutTrace.signal (env j) reset_n_id 1 0).
Lemma harmless : TrapNextReplay.failure s k=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (empty _ _ H (ResetOffers.empty_third _ _ _ _ L R))) as F.
 unfold TrapNextReplay.failure,TrapNext.xret_fault. rewrite F,andb_false_r. reflexivity.
Qed.
Theorem privilege : Safety.at_port (fst (s k)) 113.
Proof. apply (proj2 (TrapNextReplay.diagnostic _ _ _ _ L)). intros _. exact harmless. Qed.
Theorem remaining : DutTrace.safe (fst (s k)) <-> Safety.at_port (fst (s k)) 112.
Proof.
 split.
 - intro S0. exact (proj2 (proj1 (Safety.split_ports _ _ _ _ L) S0) 112%nat ltac:(unfold Safety.pending;lia)).
 - intro P. apply (proj2 (Safety.split_ports _ _ _ _ L)).
   split;[exact (proj2 (proj2 (ResetWindow.checker_window _ _ _ j _ L R ltac:(unfold k;lia))))|].
   apply (proj2 (Refinement.diagnostics _ _ _ _ L)).
   pose (st:=fst (s k)).
   destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
   pose proof (ResetOffers.empty_third _ _ _ _ L R) as Count.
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
End ResetFourth.
