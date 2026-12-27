From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineWriteState HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep
 HumaDutStqFastTypeQPlain HumaDutLdOwnerUpdate HumaDutWbRobRetained.
Import NpcDeepLdState NpcDeepLdKeep PipelineWriteState PipelineWriteDc.
From Huma Require Import HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdIqLsuBack
 HumaDutPipelineWriteWindow HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineWriteKilled HumaDutNpcDeepLdCut
 HumaDutNpcDeepLdProtect HumaDutStqFastTypeQBClear HumaDutPc.
From Huma Require Import HumaDutBus HumaDutReadZero HumaDutFrame HumaDutEdge.
Import Bus ReadZero.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
Module PipelineWriteMask.
Import PipelineWriteWindow NpcDeepLdCut.
Definition retained (s:nat->IFF) k p q b :=
 Z.testbit (bits (fst(s k)) q) b=true /\
 forall r,(k<=r<p)%nat -> StqFastTypeQBClear.cleared (fst(s r)) b=false.
Definition cancelled (s:nat->IFF) k p q :=
 let st:=fst(s p) in let b:=word st 236989 in
 NpcDeepLdFlush.killed st q=true /\
 (flag st 89879=true \/
  (flag st 236994=true /\ 0<=b<32 /\ retained s k p q b)).
Section Interval.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h k t:nat) (q:Z).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h)
 (T:(0<k<=t /\ t<h)%nat) (Q:0<=q<64) (X:PipelineWriteState.selected (fst(s k)) q)
 (B:forall u,(k<=u<t)%nat -> ~interrupt (fst(s u)) q)
 (M:forall u,(k<=u<t)%nat -> MatchDecodeBus.powered (env u)=true).
Lemma advance p: (k<=p<=t)%nat ->
 (exists u,(k<=u<p)%nat /\ cancelled s k u q) \/
 (PipelineWriteState.selected (fst(s p)) q /\ forall b,0<=b<32 -> Z.testbit (bits (fst(s p)) q) b=true ->
    retained s k p q b).
Proof.
 induction p as [|p IH];intro P;[lia|].
 destruct (Nat.eq_dec k (S p)) as [E|E].
 { rewrite <-E. right. split;[exact X|]. intros b _ V. split;[exact V|intros;lia]. }
 destruct (IH ltac:(lia)) as [(u&U&Y)|[D R]].
 { left. exists u. split;[lia|exact Y]. }
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as J.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ J)) as [d H].
 assert (A:LdOwnerUpdate.allocated (fst(s p)) q=false).
 { destruct (LdOwnerUpdate.allocated _ _) eqn:A;[exfalso;apply (B p ltac:(lia));right;exact A|reflexivity]. }
 destruct (NpcDeepLdFlush.killed (fst(s p)) q) eqn:G.
 - left. exists p. split;[lia|]. split;[exact G|].
   destruct (flag (fst(s p)) 89879) eqn:F;[left;reflexivity|right].
   pose proof (NpcDeepLdProtect.safe _ _ H _ Q F) as Z. cbv zeta in Z. rewrite A,G in Z.
   pose proof (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto))) as W.
   change (0<=word (fst(s p)) 236989<32) in W.
   destruct (flag (fst(s p)) 236994) eqn:V;[|specialize (Z ltac:(discriminate));discriminate].
   split;[reflexivity|]. split;[exact W|]. apply R;[exact W|].
   destruct (Z.testbit _ _) eqn:Y;[reflexivity|specialize (Z ltac:(intros;reflexivity));discriminate].
 - right. split.
   + left. exact (PipelineWriteKilled.forward _ _ _ _ L N p q ltac:(lia) Q D (B p ltac:(lia)) G (M p ltac:(lia))).
   + intros b I V.
     assert (U:busy (fst(s p)) q=true).
     { unfold busy. destruct D as [D|[D _]];unfold state in D;rewrite D;reflexivity. }
     rewrite (NpcDeepLdCut.step _ _ _ _ _ J Q),A,(NpcDeepLdProtect.prune _ _ H _ _ Q I U),
       andb_true_iff,negb_true_iff in V.
     destruct (R b I (proj1 V)) as [Y C]. split;[exact Y|].
     intros r J0. destruct (Nat.eq_dec r p) as [->|K];[exact (proj2 V)|apply C;lia].
Qed.
Theorem forced : LdOwnerUpdate.allocated (fst(s t)) q=true ->
 exists u,(k<=u<t)%nat /\ cancelled s k u q.
Proof.
 intro A. destruct (advance t ltac:(lia)) as [Y|[Y _]];[exact Y|].
 pose proof (proj1 (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) t ltac:(lia)) q Q A) as Z.
 unfold busy in Z. rewrite negb_false_iff,Z.eqb_eq in Z.
 destruct Y as [Y|[Y _]];unfold state in Y;lia.
Qed.
End Interval.
End PipelineWriteMask.
