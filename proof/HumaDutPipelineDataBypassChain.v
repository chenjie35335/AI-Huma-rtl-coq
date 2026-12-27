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

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
From Huma Require Import HumaDutPipelineDataTag.
From Huma Require Import HumaDutPipelineDataBit HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutStq.
From Huma Require Import HumaDutPipelineDataMatch HumaDutPipelineDataHeight HumaDutPipelineDataChain HumaDutPtwNextDport HumaDutPtwNextDFlow HumaDutNpcDeepLoadTlbChannel.
From Huma Require Import HumaDutPipelineDataVerified HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutPipelineDataBypassPins.
Module PipelineDataBypassChain.
Import PipelineDataBypassPins PtwDPaths PipelineDataChain PipelineDataBit.
Section Route.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Variable i:nat.
Hypothesis I0:(i<7)%nat.
Definition prev:=id (NpcDeepStaTlbSource.prev (NpcDeepStaTlbSource.port i)).
Lemma path (N:i<>O) j (J:0<=j<20):same st prev j.
Proof.
 rewrite <- (Z2Nat.id j ltac:(lia)). set (h:=Z.to_nat j). assert (A:(h<20)%nat) by (unfold h;lia).
 pose proof (PipelineDataChain.step d st 0%nat h H U ltac:(lia) A ltac:(intro X; apply False_rect; apply X; reflexivity)) as B0.
 pose proof (PipelineDataChain.step d st 1%nat h H U ltac:(lia) A (fun _=>B0)) as B1.
 pose proof (PipelineDataChain.step d st 2%nat h H U ltac:(lia) A (fun _=>B1)) as B2.
 pose proof (PipelineDataChain.step d st 3%nat h H U ltac:(lia) A (fun _=>B2)) as B3.
 pose proof (PipelineDataChain.step d st 4%nat h H U ltac:(lia) A (fun _=>B3)) as B4.
 pose proof (PipelineDataChain.step d st 5%nat h H U ltac:(lia) A (fun _=>B4)) as B5.

 unfold prev. destruct i as [|[|[|[|[|[|[|r]]]]]]];try lia;[exact B0|exact B1|exact B2|exact B3|exact B4|exact B5].
Qed.
Lemma field_vpn (N:i<>O) :sense st (prev,61)=true ->
 StqWrite.cut (word st prev) 30 20=word st 271558.
Proof.
 intro V. pose proof (proj1 (PhysicalPc.get _ _ H 271558 20 874 306 ltac:(vm_compute;auto))) as E.
 apply Z.bits_inj'. intros j I. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia.
 rewrite (proj2 (Z.ltb_ge j 0) I). destruct (20<=?j) eqn:G.
 - apply Z.leb_le in G. rewrite <- (Z.mod_small _ _ E),Z.mod_pow2_bits_high by lia. reflexivity.
 - apply Z.leb_gt in G. replace (j+30) with (30+j) by lia. exact (path N j ltac:(lia) V).
Qed.

Lemma level : sense st (place (depth i) 0)=sense st (271553,0).
Proof.
 pose proof (PipelineDataHeight.step d st 0%nat H U ltac:(lia) ltac:(intro X; apply False_rect; apply X; reflexivity)) as B0.
 pose proof (PipelineDataHeight.step d st 1%nat H U ltac:(lia) (fun _=>B0)) as B1.
 pose proof (PipelineDataHeight.step d st 2%nat H U ltac:(lia) (fun _=>B1)) as B2.
 pose proof (PipelineDataHeight.step d st 3%nat H U ltac:(lia) (fun _=>B2)) as B3.
 pose proof (PipelineDataHeight.step d st 4%nat H U ltac:(lia) (fun _=>B3)) as B4.
 pose proof (PipelineDataHeight.step d st 5%nat H U ltac:(lia) (fun _=>B4)) as B5.

 destruct i as [|[|[|[|[|[|[|r]]]]]]];try lia;[reflexivity|exact B0|exact B1|exact B2|exact B3|exact B4|exact B5].
Qed.
Lemma source o (O0:0<=o<=10) : sense st (place (active i) 0)=true ->
 pick st 10 (left i o)=StqWrite.cut (word st 271558) o 10.
Proof.
 intro V. destruct (Nat.eq_dec i O) as [E|N].
 - subst i. rewrite <- (PipelineDataTag.begin_tag _ _ H V). reflexivity.
 - assert (F:sense st (prev,61)=true) by (unfold prev;destruct i;[contradiction|exact V]).
   rewrite <- (field_vpn N F),WalkPhase.nested by lia.
   unfold left. rewrite (proj2 (Nat.eqb_neq _ _) N). reflexivity.
Qed.
End Route.
End PipelineDataBypassChain.
