From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice.
From Huma Require Import HumaDutPtwNextDChain.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbPropagate HumaDutPipelineDataBit HumaDutPtwNextDSolve HumaDutNpcDeepStaTlbPath.
From Huma Require Import HumaDutPipelineDataPermRelay HumaDutPc.
Module PipelineDataPermChain.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbChainPpn NpcDeepStaTlbSource PipelineDataPermRelay.
Lemma find_perm i x : 0<=i<8 -> origin (tail x) i=Some(perm i) /\ origin init i=Some(perm i).
Proof.
 intro J. replace i with (Z.of_nat (Z.to_nat i)) by lia.
 assert (H:(Z.to_nat i<8)%nat) by lia. revert H.
 generalize (Z.to_nat i). intros h H. do 8 (destruct h;[split;reflexivity|]);lia.
Qed.
Lemma source d st x j : observed d st -> circuit (ResultCheck.cache (page_mask 0 ps)) x=true ->
 0<=j<8 -> (id(prev x)<>0 -> sense st (id(prev x),j+1)=sense st (perm j)) ->
 sense st (id(terminal x),j)=sense st (perm j).
Proof.
 intros H A J P.
 destruct (select _ _ _ H A) as (C&W&B&y&F).
 change (Z.testbit (word st (id (terminal x))) j=sense st (perm j)).
 rewrite F. destruct (flag st (id(gate x))).
 - rewrite at_bit by (try exact C;lia). unfold incoming.
   destruct (id(prev x)=?0) eqn:R.
   + rewrite (proj2 (find_perm j x J)). reflexivity.
   + apply P. now apply Z.eqb_neq.
 - rewrite PipelineDataBit.lowbit by lia. rewrite at_bit by (try exact B;change (0<=j<49);lia).
   rewrite (proj1 (find_perm j x J)). reflexivity.
Qed.

Lemma propagate d st i h (H:observed d st) (U:routed d st)
 (I:(i<7)%nat) (J:(0<=h<8)%nat):
 let x:=port i in let r:=relay_of x in let j:=Z.of_nat h in
 (id(prev x)<>0 -> sense st (id(prev x),j+1)=sense st (perm j)) ->
 sense st (fst(dest(body r)),j+1)=sense st (perm j).
Proof.
 intros x r j P.
 destruct (NpcDeepStaTlbPropagate.row i I) as [[A B] C]. fold x r in A,B,C.
 pose proof (proj1 (forallb_forall _ _) PipelineDataPermRelay.all r C) as E.
 pose proof (proj1 (forallb_forall _ _) E h (proj2 (in_seq 8 0 h) ltac:(lia))) as M.
 unfold run in M. rewrite NpcDeepStaTlbPath.cached in M.
 refine (NpcDeepStaTlbPath.sound _ _ _ H U (sense st (perm j)) _ _ _ _ _ M).
 - unfold targets. rewrite A,B. cbn [app In]. intros p [<-|[<-|X]];[reflexivity| |].
   + exact (source _ _ x j H (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 7 0 i) ltac:(lia))) ltac:(unfold j;lia) P).
   + destruct (id(prev x)=?0) eqn:Y;[contradiction|]. destruct X as [<-|[]]. apply P. now apply Z.eqb_neq.
 - intros a b [].
Qed.
Definition stage i:=fst(dest(body(relay_of(port i)))).
Lemma field d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat):
 StqWrite.cut (word st (stage i)) 1 8=word st 271555.
Proof.
 pose proof (proj1 (PhysicalPc.get _ _ H 271555 8 874 303 ltac:(vm_compute;auto))) as E.
 apply Z.bits_inj'. intros n N. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia.
 rewrite (proj2 (Z.ltb_ge n 0) N). destruct (8<=?n) eqn:G.
 - apply Z.leb_le in G. rewrite <- (Z.mod_small _ _ E),Z.mod_pow2_bits_high by lia. reflexivity.
 - apply Z.leb_gt in G.
 rewrite <- (Z2Nat.id n ltac:(lia)). set (h:=Z.to_nat n). assert (J:(0<=h<8)%nat) by (unfold h;lia).
   pose proof (propagate d st 0%nat h H U ltac:(lia) J ltac:(intro X; apply False_rect; apply X; reflexivity)) as B0.
   pose proof (propagate d st 1%nat h H U ltac:(lia) J (fun _=>B0)) as B1.
   pose proof (propagate d st 2%nat h H U ltac:(lia) J (fun _=>B1)) as B2.
   pose proof (propagate d st 3%nat h H U ltac:(lia) J (fun _=>B2)) as B3.
   pose proof (propagate d st 4%nat h H U ltac:(lia) J (fun _=>B3)) as B4.
   pose proof (propagate d st 5%nat h H U ltac:(lia) J (fun _=>B4)) as B5.
   pose proof (propagate d st 6%nat h H U ltac:(lia) J (fun _=>B5)) as B6.

   destruct i as [|[|[|[|[|[|[|i]]]]]]];try lia;[exact B0|exact B1|exact B2|exact B3|exact B4|exact B5|exact B6].
Qed.
End PipelineDataPermChain.
