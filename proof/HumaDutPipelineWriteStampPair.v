From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutLdOwnerRead HumaDutPipelineWriteFault HumaDutNpcDeepLdIqS2Address.
Import NpcDeepLdIqS2Address.

From Huma Require Import HumaDutPipelineWriteStampSource HumaDutPipelineWriteCurrent HumaDutPipelineWriteContest
 HumaDutPipelineWriteResource HumaDutPipelineWriteBurstTrace HumaDutPipelineWriteEpisode
 HumaDutNpcDeepLdIqS2Priority HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutStateNextProducer.

Module PipelineWriteStampPair.
Import PipelineWriteStampSource PipelineWriteContest PipelineWriteResource PipelineWriteCurrent.
Definition ordered env (s:nat->IFF) q j k r i l:=
 (14<=i<18 /\ 14<=l<18 /\ i<>l /\ 1<k<r /\ r<=S j)%nat /\
 PipelineWriteDcl.returned (fst(s(S j))) q i /\ PipelineWriteDcl.returned (fst(s(S j))) q l /\
 source env s q j i k /\ source env s q j l r /\
 bitSlice (physical (fst(s k)) i) 6 10<>bitSlice (physical (fst(s r)) l) 6 10 /\
 word (fst(s k)) (LdOwnerRead.ff q 3)=word (fst(s r)) (LdOwnerRead.ff q 3).
Definition repeated env s q j:=exists k r i l,ordered env s q j k r i l.
Lemma histories init env s j q:DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> banks s q (S j) ->
 all_live (fst(s(S j))) q -> exists k r i l,ordered env s q j k r i l /\ tracked s q j i k /\ tracked s q j l r.
Proof.
 intros L N (i&l&_&_&(I&J&D)&X&Y&_) A.
 destruct (PipelineWriteStampSource.tracking _ _ _ _ _ _ L I X (A _ I X)) as (k&U&U1).
 destruct (PipelineWriteStampSource.tracking _ _ _ _ _ _ L J Y (A _ J Y)) as (r&V&V1).
 pose proof U as [[T _] [C [_ [F M]]]]. pose proof V as [[R _] [P [_ [G B]]]].
 assert (E:k<>r) by (intros ->;exact (D (one _ _ _ _ L N i l q r ltac:(lia) C P))).
 pose proof (NpcDeepLdIqS2Priority.separate _ _ _ _ _ _ _ _ L I J D X Y) as Z.
 rewrite (NpcDeepLdIqS2Address.bank _ _ I),(NpcDeepLdIqS2Address.bank _ _ J),F,G in Z.
 destruct (Nat.lt_ge_cases k r).
 - exists k,r,i,l. split;[|exact (conj U1 V1)]. split;[lia|]. exact (conj X (conj Y (conj U (conj V (conj Z (eq_trans M (eq_sym B))))))).
 - exists r,k,l,i. split;[|exact (conj V1 U1)]. split;[lia|]. exact (conj Y (conj X (conj V (conj U (conj (fun Q=>Z (eq_sym Q)) (eq_trans B (eq_sym M))))))).
Qed.
Lemma surviving init env s j q:DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> banks s q (S j) ->
 all_live (fst(s(S j))) q -> repeated env s q j.
Proof.
 intros L N B A. destruct (histories _ _ _ _ _ L N B A) as (k&r&i&l&O&_). now exists k,r,i,l.
Qed.
Import StateNextProducer PipelineWriteFault PipelineWriteBurstTrace PipelineWriteEpisode.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ burst env s q (S j) /\ episode env s q (S j) /\
 (mismatch s p n a x y \/ all_live (fst(s(S j))) q /\ repeated env s q j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineWriteCurrent.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R&U)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj F (conj O (conj W (conj R _))))).
   destruct U as [U|U];[left;assumption|right]. split;[exact U|].
   destruct O as (k&r&i&l&t&u&_&_&_&_&_&_&_&_&_&B).
   exact (surviving _ _ _ _ q (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros b c H;apply N;lia) B U).
Qed.
End PipelineWriteStampPair.
