From Huma Require Import HumaDutPipelineCell.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepLdIqStay.
Import Bus LoadLogic ReadZero MatchDecodeBus PipelineOccupancy.
Lemma previous init env s j occ stay kept add we allow pass accepted reset :
 DutTrace.legal init env s (S j) ->
 atwidth we 1 ->
 ( atwidth occ 1 /\ atwidth stay 1 /\
 drives kept 1 (la (op occ) (op stay)) /\
 drives add 1 (VExprBinOp VBinLOr (op kept) (op we)) /\
 atwidth allow 1 /\ drives pass 1 (la (op add) (op enabled)) /\
 drives accepted 1 (la (op pass) (op allow)) /\
 drives reset 1 (ReadZero.keep 1 (op accepted)) /\
 saves occ 1 reset) ->
 flag (fst(s(S j))) (id occ)=true ->
 flag (fst(s j)) (id we)=false -> flag (fst(s j)) (id occ)=true /\ flag (fst(s j)) (id stay)=true.
Proof.
 intros L W P V A.
 destruct (PipelineCell.retained _ _ _ _ _ _ _ _ _ _ _ _ _ L W P V A) as [X [K _]].
 exact (conj X K).
Qed.
Import NpcDeepLdIqOcc NpcDeepLdIqStage NpcDeepLdIqReady.
Definition gone:=L 22802 511 720.
Definition pop st i:=Z.testbit (word st 22802) (Z.of_nat i).
Definition clear i:=VExprUniOp VUniNot (tap_expr 1 (t gone 64 (Z.of_nat i))).
Lemma checked : let f:=ResultCheck.cache (map (fun n=>existsb (Nat.eqb n) NpcDeepLdIqOcc.pages) (seq 0 776)) in
 forallb (fun i=>NpcBankCheck.drive f (NpcDeepLdIqOcc.keep (state i)) 1 (clear i)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma retained init env s j i:DutTrace.legal init env s (S j) -> (i<64)%nat ->
 live (fst(s(S j))) i=true -> active (fst(s j)) i=false ->
 live (fst(s j)) i=true /\ pop (fst(s j)) i=false.
Proof.
 intros L I V A. destruct (previous init env s j _ _ _ _ _ _ _ _ _ L
   (proj1 (verified _ I)) (ports _ I) V A) as [X Y]. split;[exact X|].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (NpcBankCheck.drive_ok _ _ _ _ (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia)))) as B.
 pose proof (RobFlags.bit_at _ _ H (t gone 64 (Z.of_nat i)) ltac:(split;[vm_compute;auto|cbn [t offset size];lia])) as T.
 pose proof (Stq.neg _ _ H (Stq.Pin (id (keep (state i))) (ReadZero.page (keep (state i))) (idx (keep (state i)))) _ _ B T) as C.
 cbn [Stq.id] in C. rewrite (ReadRoute.bit_value _ _ _ _ C) in Y. apply negb_true_iff in Y.
 unfold pop. rewrite <-Reclaim.extract by lia. exact Y.
Qed.
End NpcDeepLdIqStay.
