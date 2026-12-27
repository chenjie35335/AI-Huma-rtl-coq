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

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutStqFastTypeQBWidthGate.

From Huma Require Import HumaDutStqStaStage HumaDutStq.
From Huma Require Import HumaDutNpcDeepStaTlbDispRow HumaDutStqFastTypeQBWidthHistory
 HumaDutStqFastTypeQBWidthUnique HumaDutStqFastTypeQBWidthOneHot HumaDutStqStaReg
 HumaDutMatchDiagTrace HumaDutStqWrite.
Module NpcDeepStaTlbDispHistory.
Import StqFastTypeAmoSlots StqFastTypeAmoCause StqFastTypeQBWidthHistory.
Lemma resident init env s j t k i r :
 DutTrace.legal init env s j -> (i<64)%nat -> wrote env s j i t k -> 0<=r<32 ->
 (data (fst(s j)) (current i) (75+r) <-> data (fst(s(S t))) (compact k) (75+r)).
Proof.
 induction j as [|j IH];intros L I W R;[pose proof (proj1 (earlier _ _ _ _ _ _ W));lia|].
 rewrite (NpcDeepStaTlbDispRow.edge _ _ _ _ _ _ L I R).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (back _ _ _ _ _ _ W) as [[<- U]|[X [B [U T]]]].
 - destruct W as [[_ [B _]] [K A]]. rewrite U,B,NpcDeepStaTlbDispRow.and_iff_r.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (StqFastTypeQBWidthGate.written _ _ H i (75+r) I ltac:(lia)).
   split;[|intro Y;exists k;exact (conj K (conj A Y))].
   intros (l&M&F&Y). rewrite (StqFastTypeQBWidthUnique.compact _ _ _ _ _ H I K M A F). exact Y.
 - rewrite B,U,NpcDeepStaTlbDispRow.and_iff_r. exact (IH P I T R).
Qed.
Theorem field init env s j p t k :
 DutTrace.legal init env s j -> StqStaStage.member_port p -> routed env s j p t k ->
 StqStaReg.sent (fst(s j)) p StqStaReg.disp=StqWrite.cut (B165.val (fst(s(S t))) (compact k)) 75 32.
Proof.
 intros L P [i [I [G W]]]. destruct (StqFastTypeAmoCause.index _ P) as [K E].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 change (StqWrite.cut (word (fst(s j)) (Stq.id (StqStaStage.uop p))) 75 32=StqWrite.cut (B165.val (fst(s(S t))) (compact k)) 75 32).
 rewrite <-E. apply Z.bits_inj. intro r. unfold StqWrite.cut. rewrite !MatchDiagTrace.slice_bits by lia.
 destruct ((r<?0)||(32<=?r)) eqn:Z0;[reflexivity|]. rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in Z0.
 rewrite (Z.add_comm r 75). apply eq_true_iff_eq.
 rewrite (StqFastTypeQBWidthGate.issue _ _ H (StqFastTypeAmoCause.port p) (75+r) K ltac:(lia)).
 rewrite <- (resident _ _ _ _ _ _ _ r L I W Z0).
 split;[|intro Y;exists i;exact (conj I (conj G Y))].
 intros (l&M&F&Y). rewrite (StqFastTypeQBWidthOneHot.unique _ _ _ _ _ H K I M G F). exact Y.
Qed.
End NpcDeepStaTlbDispHistory.
