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
From Huma Require Import HumaDutStqStaBare HumaDutStqStaResult HumaDutArbKill HumaDutNpcDeepStaTlbMode
 HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbLane HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbChannel
 HumaDutNpcDeepStaTlbForward HumaDutNpcDeepLoadTlbForward HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepLoadTlbAlive
 HumaDutNpcDeepLoadTlbLive HumaDutNpcDeepStaTlbLive.
Module PipelineDataBypassConsumed.
Import PipelineDataMatch.
Definition chan i:=nth i PtwDport.channels (NpcDeepLoadTlbChannel.channel O).
Definition valid st i:= if Nat.ltb i 4 then NpcDeepLoadTlbLane.valid st (NpcDeepLoadTlbLane.path_at i)
 else NpcDeepStaTlbMode.valid st (NpcDeepStaTlbLane.path_at (i-4)).
Definition refill i:= if Nat.ltb i 4 then NpcDeepLoadTlbChannel.refill i else NpcDeepStaTlbChannel.refill (i-4).
Lemma Load d st i (H:observed d st) (U:routed d st) (I:(i<4)%nat) :
 let c:=NpcDeepLoadTlbChannel.channel i in
 NpcDeepLoadTlbLane.valid st (NpcDeepLoadTlbLane.path_at i) -> flag st (id (PtwDport.enabled c))=true -> flag st (id (PtwDport.bypass c))=true ->
 flag st (id (NpcDeepLoadTlbChannel.refill i))=true \/ word st 271558=va st i.
Proof.
 intros c V E B. unfold c in E,B.
 destruct (NpcDeepLoadTlbChannel.links _ I) as (_&A&D&X&F&G&Y).
 destruct (NpcDeepLoadTlbPort.cached st i) eqn:K.
 - left. rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ Y
     (tap_bit _ _ H _ _ _ F) (tap_bit _ _ H _ _ _ G))), (NpcDeepLoadTlbForward.inactive _ _ _ H U I K),orb_false_r in B. exact B.
 - right.
   pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (StqWrite.flagbit _ _ H StqStaBare.bare (proj1 StqStaBare.checked))) as J.
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ X (tap_bit _ _ H _ _ _ A) J)),
    (StqStaResult.bare_eq _ _ H),(NpcDeepStaTlbMode.privilege _ _ H) in E.
   apply andb_prop in E as [_ E]. apply negb_true_iff in E.
   pose proof (proj2 (proj2 (NpcDeepLoadTlbLive.valid _ _ _ H U I (NpcDeepLoadTlbAlive.agree_walk _ _ _ H U I V E K)))) as T.
   do 4 (destruct i;[exact T|]);lia.
Qed.
Lemma Sta d st i (H:observed d st) (U:routed d st) (I:(i<3)%nat) :
 let c:=NpcDeepStaTlbChannel.channel i in
 NpcDeepStaTlbMode.valid st (NpcDeepStaTlbLane.path_at i) -> flag st (id (PtwDport.enabled c))=true -> flag st (id (PtwDport.bypass c))=true ->
 flag st (id (NpcDeepStaTlbChannel.refill i))=true \/ word st 271558=va st (4+i)%nat.
Proof.
 intros c V E B. unfold c in E,B.
 destruct (NpcDeepStaTlbChannel.links _ I) as (_&A&D&X&F&G&Y).
 destruct (NpcDeepStaTlbPort.cached st i) eqn:K.
 - left. rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ Y
     (tap_bit _ _ H _ _ _ F) (tap_bit _ _ H _ _ _ G))), (NpcDeepStaTlbForward.inactive _ _ _ H U I K),orb_false_r in B. exact B.
 - right.
   pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (StqWrite.flagbit _ _ H StqStaBare.bare (proj1 StqStaBare.checked))) as J.
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ X (tap_bit _ _ H _ _ _ A) J)),
    (StqStaResult.bare_eq _ _ H),(NpcDeepStaTlbMode.privilege _ _ H) in E.
   apply andb_prop in E as [_ E]. apply negb_true_iff in E.
   pose proof (proj2 (proj2 (NpcDeepStaTlbLive.valid _ _ _ H U I (NpcDeepStaTlbAlive.agree_walk _ _ _ H U I V E K)))) as T.
   do 3 (destruct i;[exact T|]);lia.
Qed.
Lemma split d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat) :
 valid st i -> flag st (id (PtwDport.enabled (chan i)))=true -> flag st (id (PtwDport.bypass (chan i)))=true ->
 flag st (id (refill i))=true \/ word st 271558=va st i.
Proof.
 destruct i;[exact (Load d st 0%nat H U ltac:(lia))|].
 destruct i;[exact (Load d st 1%nat H U ltac:(lia))|].
 destruct i;[exact (Load d st 2%nat H U ltac:(lia))|].
 destruct i;[exact (Load d st 3%nat H U ltac:(lia))|].
 destruct i;[exact (Sta d st 0%nat H U ltac:(lia))|].
 destruct i;[exact (Sta d st 1%nat H U ltac:(lia))|].
 destruct i;[exact (Sta d st 2%nat H U ltac:(lia))|]. lia.
Qed.
End PipelineDataBypassConsumed.
