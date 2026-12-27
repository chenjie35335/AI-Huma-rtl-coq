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
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutMatchPipeEdge HumaDutStq.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoCompact
 HumaDutStqFastTypeAmoIssue.

From Huma Require Import HumaDutStqFastTypeQBWidthGate.

From Huma Require Import HumaDutStqFastTypeQBWidthRow HumaDutStqStaStage HumaDutStq.
From Huma Require Import HumaDutNpcDeepStaTlbDispRow HumaDutStqFastTypeQBWidthHistory
 HumaDutStqFastTypeQBWidthUnique HumaDutStqFastTypeQBWidthOneHot HumaDutStqStaReg
 HumaDutMatchDiagTrace HumaDutStqWrite HumaDutMatchPath.
From Huma Require Import HumaDutNpcDeepStaTlbDispDecode HumaDutNpcDeepStaTlbDispSent
 HumaDutNpcDeepStaTlbDispHistory HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQBWidthOrigin
 HumaDutStqFastTypeQBPayload HumaDutCsrPathFlow HumaDutGprOrigin HumaDutGprOriginMatch HumaDutPc HumaDutBus.
Import Bus.
From Huma Require Import HumaDutNpcDeepStaTlbRsHistory HumaDutNpcDeepStaTlbRsSent
 HumaDutNpcDeepSrcFlow HumaDutCsrPathIqRs1.
Module NpcDeepStaTlbRsNames.
Import StqFastTypeAmoSlots StqFastTypeQBWidthHistory.
Lemma physical d st k : observed d st -> (k<8)%nat ->
 StqWrite.cut (B165.val st (compact k)) 154 7 = word st (CsrPathIqRs1.ren k) /\
 StqWrite.cut (B165.val st (compact k)) 128 1 = NpcDeepSrcFlow.rb NpcDeepSrcFlow.Src st k.
Proof.
 intros H K. destruct (proj1 (lane _ K)) as [A W].
 assert (D:B165.field (compact k) 154 7=Some (Some (Tap (CsrPathIqRs1.ren k) 7 None 848 (886+35*k)))).
 { do 8 (destruct k;[reflexivity|]);lia. }
 assert (E:B165.field (compact k) 128 1=Some (Some (Tap (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src k) 1 None 848 (883+35*k)))).
 { do 8 (destruct k;[reflexivity|]);lia. }
 rewrite (B165.slice _ _ (compact k) 154 7 _ H A ltac:(lia) ltac:(lia) ltac:(lia) D),
   (B165.slice _ _ (compact k) 128 1 _ H A ltac:(lia) ltac:(lia) ltac:(lia) E).
 split;[reflexivity|].
 change (word st (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src k)=StqWrite.cut (word st (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src k)) 0 1).
 rewrite StqWrite.cut_zero by lia. symmetry. apply Z.mod_small.
 exact (proj1 (PhysicalPc.get d st H (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src k) 1 848 (883+35*k)
  ltac:(do 8 (destruct k;[vm_compute;auto|]);lia))).
Qed.
Theorem value init env s t k m p :
 DutTrace.legal init env s m -> (k<8)%nat ->
 StqStaStage.member_port p -> routed env s m p t k -> StqFastTypeQOrigin.kind (fst(s(S t))) k=6 ->
 let u:=word (fst(s m)) (Stq.id (StqStaStage.uop p)) in
 StqWrite.cut u 151 7=word (fst(s(S t))) (CsrPathIqRs1.ren k) /\ StqWrite.cut u 125 1=1.
Proof.
 intros L I P X K u.
 pose proof X as [i [_ [_ W]]]. pose proof (proj1 (earlier _ _ _ _ _ _ W)) as R.
 pose proof (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) as T.
 destruct (Frame.at_edge _ _ _ _ T) as [d H].
 destruct (physical d _ _ H I) as [A B]. split.
 - exact (eq_trans (NpcDeepStaTlbRsHistory.field true _ _ _ _ _ _ _ L P X) A).
 - refine (eq_trans (NpcDeepStaTlbRsHistory.field false _ _ _ _ _ _ _ L P X) (eq_trans B _)).
   rewrite (NpcDeepSrcFlow.latchR _ _ _ _ _ NpcDeepSrcFlow.Src T I).
   exact (NpcDeepStaTlbRsSent.sent _ _ _ _ _ T I K).
Qed.
End NpcDeepStaTlbRsNames.
