From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
From Huma Require Import HumaDutPipelineDataTag.
Module PipelineDataBit.
Import LoadLogic ArbBus PtwDPaths PtwDChoice Select NpcDeepStaTlbSource PipelineDataRelay PipelineDataTag.
Lemma lowbit v z i: 0<=i<49 -> Z.testbit (parts v z 12 49) i=Z.testbit z i.
Proof.
 intro I. assert (E : forall x, Z.testbit (StqWrite.cut x i 1) 0=Z.testbit x i).
 { intro x. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia. reflexivity. }
 rewrite <-!E,StqWrite.cut_split by lia.
 now rewrite (proj2 (Z.ltb_lt i 49) ltac:(lia)).
Qed.
Lemma orig x j : 0<=j<20 -> origin (tail x) (29+j)=Some (place (vpn x) j) /\
 origin init (29+j)=Some (236237,j).
Proof.
 intro J. rewrite <- (Z2Nat.id j ltac:(lia)).
 assert (H:(Z.to_nat j<20)%nat) by lia. revert H.
 generalize (Z.to_nat j). intros h H. do 20 (destruct h;[split;reflexivity|]);lia.
Qed.
Definition same st z j:= sense st (z,61)=true -> sense st (z,30+j)=sense st (271558,j).
Lemma live d st i j (H:observed d st) (I:(i<7)%nat) (J:0<=j<20):
 let x:=port i in (id(prev x)<>0 -> same st (id(prev x)) j) ->
 sense st (matched i,0)=true -> sense st (id(terminal x),60)=true ->
 sense st (id(terminal x),29+j)=sense st (271558,j).
Proof.
 intros x P M.
 pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 7 0 i) ltac:(lia))) as D.
 destruct (select d st x H D) as (C&W&B&y&F).
 change (Z.testbit (word st (id(terminal x))) 60=true ->
    Z.testbit (word st (id(terminal x))) (29+j)=Z.testbit (word st 271558) j).
 rewrite F. destruct (flag st (id(gate x))).
 - rewrite (at_bit _ _ 60 C ltac:(lia)),(at_bit _ _ (29+j) C ltac:(lia)). unfold incoming.
   destruct (id(prev x)=?0) eqn:R.
   + rewrite (proj2 (orig x j J)). intro A. rewrite <- (begin_tag _ _ H A). reflexivity.
   + unfold same in P. replace (30+j) with (29+j+1) in P by lia. apply P. now apply Z.eqb_neq.
 - intros _. rewrite lowbit by lia.
   rewrite at_bit by (try exact B;change (0<=29+j<49);lia).
   rewrite (proj1 (orig x j J)),<- (found _ _ _ H I M).
   symmetry. exact (tapped _ _ _ _ (proj2 (proj2 (match_pin i I))) J).
Qed.
End PipelineDataBit.
