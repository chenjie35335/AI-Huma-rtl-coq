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
From Huma Require Import HumaDutPipelineDataBit HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutStq.
Module PipelineDataChain.
Import PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbPath NpcDeepStaTlbSource NpcDeepStaTlbChainPpn PipelineDataRelay PipelineDataTag PipelineDataBit.
Lemma pair p q : samepoint p q=true -> p=q.
Proof.
 destruct p,q. unfold samepoint. cbn. rewrite andb_true_iff,!Z.eqb_eq. intros [-> ->]. reflexivity.
Qed.
Lemma step d st i h (H:observed d st) (U:routed d st) (I:(i<7)%nat) (J:(h<20)%nat):
 let x:=port i in let r:=relay_of x in let j:=Z.of_nat h in
 (id(prev x)<>0 -> same st (id(prev x)) j) -> same st (fst(dest(body r))) j.
Proof.
 intros x r j P.
 pose proof (proj1 (forallb_forall _ _) PipelineDataRelay.all i (proj2 (in_seq 7 0 i) ltac:(lia))) as A.
 pose proof (proj1 (forallb_forall _ _) A h (proj2 (in_seq 20 0 h) ltac:(lia))) as T.
 unfold PipelineDataRelay.run in T. rewrite PipelineDataPath.cached in T.
 refine (PipelineDataPath.sound _ _ _ H U (sense st (271558,j)) _ _ _ _ _ _ T).
 - intros fs p q K. unfold leaf. fold x. rewrite !orb_true_iff,!andb_true_iff.
   intros [[[[V E] F]|[[L V] E]]|[V E]];apply pair in V,E;subst p q.
   + exact (live _ _ i j H I ltac:(unfold j;lia) P (fact _ _ _ _ K F)).
   + apply P. now apply negb_true_iff,Z.eqb_neq in L.
   + intro Z. unfold sense. cbn [fst snd]. now rewrite (begin_tag _ _ H Z).
 - intros a b [].
Qed.
Lemma paths d st (H:observed d st) (U:routed d st) j (J:0<=j<20):same st 284384 j.
Proof.
 rewrite <- (Z2Nat.id j ltac:(lia)). set (h:=Z.to_nat j). assert (A:(h<20)%nat) by (unfold h;lia).
 pose proof (step d st 0%nat h H U ltac:(lia) A ltac:(intro X; apply False_rect; apply X; reflexivity)) as B0.
 pose proof (step d st 1%nat h H U ltac:(lia) A (fun _=>B0)) as B1.
 pose proof (step d st 2%nat h H U ltac:(lia) A (fun _=>B1)) as B2.
 pose proof (step d st 3%nat h H U ltac:(lia) A (fun _=>B2)) as B3.
 pose proof (step d st 4%nat h H U ltac:(lia) A (fun _=>B3)) as B4.
 pose proof (step d st 5%nat h H U ltac:(lia) A (fun _=>B4)) as B5.
 pose proof (step d st 6%nat h H U ltac:(lia) A (fun _=>B5)) as B6.
 exact B6.
Qed.
Lemma field_vpn d st (H:observed d st) (U:routed d st) :sense st (284384,61)=true ->
 StqWrite.cut (word st 284384) 30 20=word st 271558.
Proof.
 intro V. pose proof (proj1 (PhysicalPc.get _ _ H 271558 20 874 306 ltac:(vm_compute;auto))) as E.
 apply Z.bits_inj'. intros i I. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia.
 rewrite (proj2 (Z.ltb_ge i 0) I). destruct (20<=?i) eqn:G.
 - apply Z.leb_le in G. rewrite <- (Z.mod_small _ _ E),Z.mod_pow2_bits_high by lia. reflexivity.
 - apply Z.leb_gt in G. replace (i+30) with (30+i) by lia. exact (paths _ _ H U i ltac:(lia) V).
Qed.
End PipelineDataChain.
