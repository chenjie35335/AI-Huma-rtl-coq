From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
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

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.

From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteFeedback.
Import PipelineWriteFeedback.

From Huma Require Import HumaDutPipelineWriteHistory HumaDutLdOwnerRead HumaDutNpcDeepLdIqS2Address.
Import NpcDeepLdIqS2Address.

From Huma Require Import HumaDutPipelineWriteStamp HumaDutPipelineWritePower
 HumaDutPipelineWriteContest.
From Huma Require Import HumaDutPipelineWriteRsMux HumaDutPipelineWriteCache
 HumaDutPipelineWriteStampSource HumaDutPipelineWriteInput HumaDutPipelineWriteHold
 HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutNpcDeepLdIqS2Grant HumaDutNpcDeepLdIqS2Switch
 HumaDutExLoadResponse HumaDutArbBus HumaDutPc HumaDutPipelineWriteIndex.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaNative HumaDutStqWrite.
Import HumaNative.
Module PipelineEpochReply.
Import PipelineWriteCache PipelineWriteHistory PipelineWriteStamp PipelineWriteStampSource.
Import NpcDeepLdIqS2Switch.
Lemma fourth d st q:observed d st -> NpcDeepLdIqS2Switch.response st q 17 ->
 (flag st (id (PipelineWriteCache.live 17))=true /\ word st 177376=word st 193226) \/
 (flag st 177355=true /\ NpcDeepLdIqS2Switch.saved st q).
Proof.

 intros H [V [K R]].
 assert (T:atwidth switch 1 /\ atwidth (NpcDeepLdIqS2Record.old NpcDeepLdIqS2Record.previous) 1 /\ atwidth (live 17) 1 /\
  drives (L 177375 133 798) 1 (VExprCond (op switch) (node 271577) (op (live 17))) /\
  ArbBus.valid other /\ atwidth (reply 17) 32 /\
  drives (L 177376 133 799) 32 (VExprCond (op switch) (ArbBus.expr other) (op (reply 17))))
 by (vm_compute;repeat constructor;discriminate).
 destruct T as (A&B&C&D&E&F&G).
 pose proof (tap_bit _ _ H _ _ _ A) as U.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D U
    (PhysicalPc.get _ _ H _ _ _ _ B) (PhysicalPc.get _ _ H _ _ _ _ C)) as X.
 pose proof (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) G U
    (ArbBus.evaluate _ _ _ H E) (PhysicalPc.get _ _ H _ _ _ _ F)) as Y.
 change (word st (id (L 177375 133 798))=?1=true) in V.
 assert (W:packet (word st (id (L 177376 133 799))) q) by exact (conj K R).
 rewrite X in V. rewrite Y in W. destruct (flag st (id switch)) eqn:Z.
 - right. split;[exact Z|]. split;[exact (condition d st H Z)|]. split;[exact V|].
   pose proof (proj2 W) as T.
   change (StqWrite.cut (parts 0 (word st 271576) 1 31) 0 6=q) in T.
   rewrite StqWrite.cut_split in T by lia. exact T.
 - left. split;[exact V|exact Y].
Qed.
Lemma route d st q i:observed d st -> (14<=i<18)%nat -> NpcDeepLdIqS2Switch.response st q i ->
 (flag st (id (PipelineWriteCache.live i))=true /\
 word st (id (snd (PipelineWriteIndex.route i)))=word st (id (reply i))) \/
 (i=17%nat /\ flag st 177355=true /\ NpcDeepLdIqS2Switch.saved st q).
Proof.
 intros H I R. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 try (left;exact (conj (proj1 R) eq_refl)).
 destruct (fourth _ _ _ H R) as [A|A];auto.
Qed.
Definition normal (env:nat->State) (s:nat->IFF) q i k j :=
 flag (fst(s j)) (id (hit i))=true /\ trail s i q k j /\
 PipelineWriteContest.claimed env s i q k /\ flag (fst(s(Nat.pred k))) (id (gate (row i)))=true /\
 word (fst(s k)) (LdOwnerRead.ff q 3)=word (fst(s j)) (LdOwnerRead.ff q 3) /\
 (forall t,(k<=S t<=j)%nat -> MatchDecodeBus.powered (env t)=true).
Lemma prior init env s j i q :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteRsMux.response (fst(s(S j))) q i ->
 (exists k,normal env s q i k (S j)) \/
 (i=17%nat /\ flag (fst(s(S j))) 177355=true /\ flag (fst(s j)) 177400=true /\
  launch (fst(s j)) (fst(s(S j))) i q).
Proof.
 intros L I (A&B&C&D). destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (route _ _ q i H I (conj A (conj B C))) as [[V W]|[E [J Z]]].
 2: { subst i. right. exact (conj eq_refl (conj J (proj2 (NpcDeepLdIqS2Grant.recovered _ _ _ _ _ L Z)))). }
 left. destruct (PipelineWriteCache.selected _ _ _ H I (PipelineWriteCache.empty _ _ _ _ L) V) as [F Y].
 assert (P:packet (word (fst(s(S j))) (id (slot i))) q) by (rewrite <-Y,<-W;exact (conj B C)).
 assert (X:actual (fst(s(S j))) i=word (fst(s(S j))) (LdOwnerRead.ff q 3))
   by (unfold actual;rewrite <-Y,<-W;exact D).
 pose proof (PipelineWriteAgain.active _ _ _ H I F) as Act.
 destruct (back _ _ _ _ _ _ (queued (fst(s(S j))) i) _ L I ltac:(lia)
   (or_introl (conj (conj Act P) (conj eq_refl X)))) as (k&T&U&_&Z&G&R).
 assert (Tr:trail s i q k (S j)).
 { split;[exact T|]. split;[exact U|].
   intros t J. destruct (R _ J) as [[D0 _]|[[B0 _] [D0 _]]];[left;exact D0|right;exact (conj B0 D0)]. }
 assert (Pw:forall t,(k<=S t<=S j)%nat -> MatchDecodeBus.powered (env t)=true).
 { intros t T0. destruct (Nat.eq_dec t j) as [->|M].
   - exact (PipelineWritePower.slot _ _ _ _ _ L I Act).
   - pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as J.
     destruct (proj2 (proj2 Tr) (S t) ltac:(lia)) as [[B0 _]|[_ [B0 _]]].
     + exact (proj1 (proj2 (PipelineWriteInput.queued _ _ _ _ _ _ J I
         (proj1 (PipelineWriteHold.verify i I)) B0))).
     + exact (PipelineWritePower.slot _ _ _ _ _ J I B0). }
 exists k. split;[exact F|]. split;[exact Tr|]. split.
 - exact (conj (proj1 T) (conj (Pw (Nat.pred k) ltac:(lia)) U)).
 - exact (conj G (conj Z Pw)).
Qed.
End PipelineEpochReply.
