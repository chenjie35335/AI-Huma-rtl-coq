From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutNpcDeepLdIqAluFeed
 HumaDutNpcDeepMaskBase HumaDutStqFastTypeQBFwdRoute HumaDutStqFastGate HumaDutTrace HumaDutEdge
 HumaDutWbRobRetained HumaDutStqDataMerge HumaDutPc HumaDutBus HumaDutReadRoute.
Import LoadLogic Bus ReadZero WbRobRetained NpcDeepLdIqAluFeed StqFastGate StqFastTypeQBFwdRoute.

From Huma Require Import HumaDutPipelineCarryMask HumaDutPipelineWakeYoung HumaDutNpcDeepLdIqAluResident
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldDest HumaDutStqFastTypeQBWakeStart HumaDutWbRobCommit
 HumaDutRobDoneRecovery HumaDutPipelineCoverage HumaDutPipelineJoint
 HumaDutNpcDeepLdIqAgLock.
From Huma Require Import HumaDutNpcDeepLdIqBruRelay HumaDutNpcDeepLdIqStaPressure
 HumaDutNpcDeepLdIqStdPressure HumaDutNpcDeepLdIqAgLive HumaDutStqFastTypeQBWakeCsrComplete
 HumaDutStqFastTypeQBFwdFree HumaDutStateNextLocal HumaDutGuard.
Module PipelineZicsrSelected.
Section Current.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat) (v:Z).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQPlain.no_atomic s (S j).
Hypothesis J:(0<j)%nat.
Hypothesis Run:flag (fst(s j)) PhysicalGuard.running=true.
Hypothesis NZ:v<>0.
Hypothesis No:forall n,StateNextLocal.reserved (fst(s j)) n -> recorded_tag (fst(s j)) n<>v.
Let K:=DutEdge.previous _ _ _ _ L.
Let P:=PipelineJoint.plain s (S j) j N ltac:(lia).
Lemma alu u:(u<4)%nat -> StqDataMerge.hit (fst(s j)) v (feed (line u))=true -> False.
Proof.
 intros U H.
 destruct (NpcDeepLdIqAluFeed.prior _ _ _ j u v K J ltac:(lia) H) as (k&n&M&A&D).
 pose proof A as (T&E&X&G&Y&Z).
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ K (PipelineJoint.plain _ _ j N ltac:(lia)))) as C.
 destruct (NpcDeepLdIqAluResident.resident _ _ _ _ _ u k K C M ltac:(lia) (or_introl A)
   (conj T (conj E (conj X Z))) (StqFastTypeQBHeldBefore.power _ _ _ _ K Run)) as [Em [Active Pend]].
 pose proof (StqFastTypeQBHeldDest.owner _ _ _ _ _ _ _ K M Em Z) as Tag. rewrite D in Tag.
 exact (No n (conj Active (fun eq=>NZ (eq_trans (eq_sym Tag) eq))) Tag).
Qed.
Theorem selected:StqFastTypeQBFwdFree.selected (fst(s j)) v.
Proof.
 intros i I0 G. destruct (lt_dec i 12).
 { clear P. pose proof (PipelineJoint.plain s (S j) j N ltac:(lia)) as B.
   unfold K in *. pose proof (DutEdge.previous _ _ _ _ L) as D.
   destruct j as [|q];[lia|].
   destruct (lt_dec i 6);[rewrite (NpcDeepLdIqBruRelay.excluded _ _ _ _ v i D ltac:(lia)) in G;discriminate|].
   destruct (lt_dec i 9);[rewrite (NpcDeepLdIqStdPressure.excluded _ _ _ _ v i D ltac:(lia)) in G;discriminate|].
   rewrite (NpcDeepLdIqStaPressure.excluded _ _ _ _ v i D B ltac:(lia)) in G. discriminate. }
 destruct (lt_dec i 16).
 { destruct (NpcDeepLdIqAgLive.owner _ _ _ _ i v L N ltac:(lia) G J) as (q&b&_&_&_&_&Active&Tag).
   exfalso. exact (No b (conj Active (fun eq=>NZ (eq_trans (eq_sym Tag) eq))) Tag). }
 destruct (Nat.eq_dec i 24) as [->|X].
 { exact (StqFastTypeQBWakeCsrComplete.priority _ _ _ _ v K P J G). }
 destruct (in_dec Nat.eq_dec i [16;17;19;21;23;26]%nat) as [B|B].
 { cbn [In] in B. repeat destruct B as [<-|B];try exact I. contradiction. }
 cbn [In] in B. assert (i=18 \/ i=20 \/ i=22 \/ i=25)%nat as [->|[->|[->| ->]]] by lia;exfalso.
 - exact (alu 3%nat ltac:(lia) G).
 - exact (alu 2%nat ltac:(lia) G).
 - exact (alu 1%nat ltac:(lia) G).
 - exact (alu O ltac:(lia) G).
Qed.
End Current.
End PipelineZicsrSelected.
