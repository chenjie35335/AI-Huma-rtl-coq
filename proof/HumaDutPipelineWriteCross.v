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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutLdOwnerRead.
From Huma Require Import HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg
 HumaDutStqFastTypeQPlain HumaDutLdOwnerUpdate HumaDutWbRobRetained.
Import NpcDeepLdKeep PipelineWriteDc.
From Huma Require Import HumaDutPipelineWriteHistory HumaDutPipelineWriteWindow
 HumaDutPipelineWriteOverlap HumaDutPipelineWriteTrigger HumaDutPipelineWriteDcl
 HumaDutPipelineLoadPending HumaDutStateNextProducer.
Import PipelineWriteHistory PipelineWriteWindow PipelineWriteOverlap PipelineWriteTrigger.
From Huma Require Import HumaDutPipelineWriteEpoch HumaDutPipelineEpoch HumaDutPipelineWriteEvent HumaDutPipelineWriteRsMux HumaDutPipelineWriteRs.
Module PipelineWriteCross.
Definition incident st q:= LdOwnerUpdate.allocated st q=true \/
 (PipelineWriteDc.returned st q=true /\ exists b,(14<=b<18)%nat /\ PipelineWriteRsMux.response st q b).
Definition crossed (s:nat->IFF) q j:=exists k p i l t,
 (14<=i<18 /\ 14<=l<18 /\ i<>l /\ k<=t<p)%nat /\
 PipelineWriteDcl.returned (fst(s j)) q i /\ PipelineWriteDcl.returned (fst(s j)) q l /\
 trail s i q k j /\ trail s l q p j /\
 state (fst(s k)) q=2 /\ command (fst(s k)) q /\ state (fst(s p)) q=2 /\
 incident (fst(s t)) q /\ (forall u,(k<=u<t)%nat -> ~interrupt (fst(s u)) q).
Lemma earlier (s:nat->IFF) k p q:
 (exists t,(k<=t<p)%nat /\ interrupt (fst(s t)) q) ->
 exists t,(k<=t<p)%nat /\ interrupt (fst(s t)) q /\ (forall u,(k<=u<t)%nat -> ~interrupt (fst(s u)) q).
Proof.
 induction p as [|p IH];[intros (t&J&_);lia|].
 assert (D:(exists t,(k<=t<p)%nat /\ interrupt (fst(s t)) q) \/
    (forall u,(k<=u<p)%nat -> ~interrupt (fst(s u)) q)).
 { clear IH. induction p as [|p IH];[right;intros;lia|].
   destruct IH as [(t&J&X)|A];[left;exists t;split;[lia|exact X]|].
   destruct (Nat.lt_ge_cases p k) as [B|B];[right;intros;lia|].
   unfold interrupt. destruct (PipelineWriteDc.returned (fst(s p)) q) eqn:F.
   - left. exists p. split;[lia|left;exact F].
   - destruct (LdOwnerUpdate.allocated (fst(s p)) q) eqn:G.
     + left. exists p. split;[lia|right;exact G].
     + right. intros u U. destruct (Nat.eq_dec u p) as [->|N].
       * rewrite F,G. intros [D|D];discriminate D.
       * apply A;lia. }
 intros (t&J&X). destruct D as [D|D].
 - destruct (IH D) as (r&K&E). exists r. split;[lia|exact E].
 - assert (Y:t=p) by (destruct (Nat.eq_dec t p);[assumption|exfalso;exact (D t ltac:(lia) X)]).
   subst t. exists p. exact (conj J (conj X D)).
Qed.
Theorem reduce init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> pending s q j -> crossed s q j.
Proof.
 intros L N Q (k&p&i&l&G&A&B&K&P).
 destruct G as [I [U [D T]]]. destruct k as [|k];[destruct K;lia|].
 pose proof K as [J [[_ [V O]] _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as F.
 assert (Y:ReadZero.id (PipelineWriteEpoch.tag i)=PipelineEpoch.epoch i).
 { assert (E:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
   destruct E as [->|[->|[->| ->]]];reflexivity. }
 assert (E:epoch (fst(s(S k))) i=word (fst(s(S k))) (LdOwnerRead.ff q 3)).
 { unfold epoch. rewrite Y,(PipelineEpoch.fired _ _ _ _ _ F I),O. reflexivity. }
 destruct (PipelineWriteEvent.live _ _ _ _ L N _ _ _ I A K) as [X [R Z]].
 pose proof (proj1 (PipelineWriteEvent.live _ _ _ _ L N _ _ _ U B P)) as X1.
 destruct (Frame.at_edge _ _ _ _ F) as [d H].
 pose proof (match_request _ _ _ _ H Q I V O Z E R X) as C.
 destruct (earlier s (S k) p q (crossing _ _ _ _ L N (S k) p q
    ltac:(pose proof (proj1 P);lia) Q X C X1)) as (t&W&M&Before).
 exists (S k),p,i,l,t. split;[lia|].
 refine (conj A (conj B (conj K (conj P (conj X (conj C (conj X1 (conj _ Before)))))))).
 destruct M as [M|M];[right|left;exact M]. split;[exact M|].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(pose proof (proj1 P);lia))) as [d1 H1].
 exact (PipelineWriteRs.match_slot _ _ _ H1 Q M).
Qed.
Theorem compare init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 StateNextProducer.issued (fst(s p)) n a x -> StateNextProducer.issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s p)) q=true /\
   LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\ state (fst(s p)) q=9 /\ crossed s q (S j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineLoadPending.compare _ _ _ _ L N p a n m x y T A X Y) as [D [E|(j&q&J&Q&V&I&B&C)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj Q (conj V (conj I (conj B _))))).
   exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros u b P;apply N;lia) Q C).
Qed.
End PipelineWriteCross.
