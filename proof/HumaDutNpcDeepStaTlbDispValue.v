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
Module NpcDeepStaTlbDispValue.
Import StqFastTypeAmoSlots StqFastTypeQBWidthHistory CsrPathFlow.
Lemma physical d st k : observed d st -> (k<8)%nat ->
 StqWrite.cut (B165.val st (compact k)) 75 32 = rb Imm st k.
Proof.
 intros H K. destruct (proj1 (lane _ K)) as [A W].
 assert (D:B165.field (compact k) 75 32=Some (Some (Tap (ren Imm k) 32 None 848 (873+35*k)))).
 { do 8 (destruct k;[reflexivity|]);lia. }
 rewrite (B165.slice _ _ (compact k) 75 32 _ H A ltac:(lia) ltac:(lia) ltac:(lia) D).
 change (word st (ren Imm k)=StqWrite.cut (word st (ren Imm k)) 0 32).
 rewrite StqWrite.cut_zero by lia. symmetry. apply Z.mod_small.
 exact (proj1 (PhysicalPc.get d st H (ren Imm k) 32 848 (873+35*k)
  ltac:(do 8 (destruct k;[vm_compute;auto|]);lia))).
Qed.
Theorem value init env s j i t k m p :
 DutTrace.legal init env s j -> StqFastTypeQBPayload.span env s j i (S t) k -> (m<j)%nat ->
 StqStaStage.member_port p -> routed env s m p t k -> StqFastTypeQOrigin.kind (fst(s(S t))) k=6 ->
 StqStaReg.sent (fst(s m)) p StqStaReg.disp=
 NpcDeepStaTlbDispDecode.displacement (GprOriginMatch.insn (GprOrigin.source s j i)) mod 2^32.
Proof.
 intros L B M P X K. pose proof (proj1 (proj1 (proj2 (proj2 (proj1 B))))) as I.
 pose proof (proj1 (proj2 B)) as R. pose proof (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) as T.
 destruct (Frame.at_edge _ _ _ _ T) as [d H].
 rewrite (NpcDeepStaTlbDispHistory.field _ _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ m L ltac:(lia)) P X).
 rewrite (physical d _ _ H I),(latchR _ _ _ _ _ Imm T I),(StqFastTypeQBWidthOrigin.packet _ _ _ _ _ _ _ L B).
 exact (NpcDeepStaTlbDispSent.sent _ _ _ _ _ T I K).
Qed.
End NpcDeepStaTlbDispValue.
