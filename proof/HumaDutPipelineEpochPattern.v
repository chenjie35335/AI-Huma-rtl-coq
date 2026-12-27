From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineWriteStampSource.
Import PipelineWriteStampSource.

Import PipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochThird HumaDutPipelineEpochForty.
Import PipelineEpochThird.

From Huma Require Import HumaDutPipelineEpochRate HumaDutPipelineWriteCount.

Import PipelineEpochRate.

From Huma Require Import HumaDutPipelineEpochDebit HumaDutPipelineEpochRapid.
Import PipelineEpochDebit.

From Huma Require Import HumaDutPipelineEpochFast.
Module PipelineEpochPattern.
Definition schedule env s q k m:=forall y, Z.of_nat y<8*m ->
 let a:=(k+5+5*y)%nat in
 alloc s q a=true /\ sent s q (a+2)%nat=true /\
 (Z.of_nat (S y)<8*m -> PipelineEpochFast.prompt env s q (a+2)%nat).
Lemma tight init env s j q k r i l m :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k -> count s q k r=16*m ->
 Z.of_nat (r-k)<=40*m+3 ->
 (exists t,(k<=t<r)%nat /\ quiet s q k t /\ past env s q i k t) \/
 (Z.of_nat (r-k)=40*m+3 /\ NpcDeepLdFlush.killed (fst(s k)) q=true /\
 (PipelineWriteCount.need s k q<=6)%nat /\ schedule env s q k m).
Proof.
 intros L N Q O Tr E D.
 destruct (necessary _ _ _ _ _ _ _ _ _ L N Q O Tr) as (t&T&W&[Y|[Y (u&x&U&V&Prof&M&X&Z&A&B&_) ]]).
 - left. exists t. auto.
 - right. destruct Y as (w&_&_&_&C&_&F).
   assert (H:x=m) by lia. subst x.
   assert (G:t=(k+5)%nat) by lia. subst t.
   assert (J:(0<PipelineWriteCount.need s u q)%nat) by (unfold PipelineWriteCount.need;lia).
   assert (Y:u=k) by lia. subst u.
   split;[lia|]. split;[exact V|]. split;[lia|].
   destruct O as ([I [J0 [_ [K R]]]]&X0&_&Src&Src2&_).
   assert (Power:forall v,(k<=v<r)%nat -> MatchDecodeBus.powered (env v)=true).
   { intros v T0. exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ v L I X0 (proj1 Src) ltac:(lia)). }
   pose proof (PipelineEpochThird.sent _ _ _ _ q r l L Q ltac:(lia) (proj1 (proj2 Src2))) as R0.
   set (n:=Z.to_nat (8*m-1)).
   unfold spent in A.
   destruct (PipelineEpochRapid.minimum _ _ _ _ _ L N Q n (k+5)%nat (Nat.pred r)
     ltac:(lia) ltac:(intros;apply Power;lia) C R0 ltac:(unfold n;lia)) as [_ P].
   specialize (P ltac:(unfold n;lia)).
   intros y U0 a.
   pose proof (P y ltac:(unfold n;lia)) as [Alloc Sent].
   split;[exact Alloc|]. split;[exact Sent|].
   intro Y0. pose proof (proj1 (P (S y) ltac:(unfold n;lia))) as B0.
   apply (PipelineEpochFast.reply _ _ _ _ q (a+2)%nat L N Q ltac:(unfold a;lia)
     ltac:(intros;apply Power;unfold a in *;lia) Sent).
   replace (a+2+3)%nat with (k+5+5*S y)%nat by (unfold a;lia). exact B0.
Qed.
Theorem minimum init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k -> (r-k<=43)%nat ->
 (exists t,(k<=t<r)%nat /\ quiet s q k t /\ past env s q i k t) \/
 ((r-k=43)%nat /\ NpcDeepLdFlush.killed (fst(s k)) q=true /\
 (PipelineWriteCount.need s k q<=6)%nat /\ schedule env s q k 1).
Proof.
 intros L N Q O Tr D.
 destruct (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (m&M&E&B).
 assert (Y:m=1) by lia. subst m.
 destruct (tight _ _ _ _ _ _ _ _ _ _ L N Q O Tr E ltac:(lia)) as [A|[A C]].
 - now left.
 - right. split;[lia|exact C].
Qed.
End PipelineEpochPattern.
