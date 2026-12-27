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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
Module StqFastTypeQBUnion.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBNow StqFastTypeQBOrigin StqFastTypeQBFire.
Definition acc i:=nth i [(ReadZero.L 158739 644 359);(ReadZero.L 158745 649 123);(ReadZero.L 158777 649 761);(ReadZero.L 158780 650 996);(ReadZero.L 158786 743 187);(ReadZero.L 158811 744 472);(ReadZero.L 158826 745 261);(ReadZero.L 158838 754 41)] (ReadZero.L 0 0 0).
Definition masked i:=nth i [(ReadZero.L 158737 643 577);(ReadZero.L 158742 643 578);(ReadZero.L 158760 643 579);(ReadZero.L 158779 643 580);(ReadZero.L 158781 643 581);(ReadZero.L 158806 643 582);(ReadZero.L 158824 643 583);(ReadZero.L 158828 643 584)] (ReadZero.L 0 0 0).
Lemma links i : (i<8)%nat ->
 atwidth (grant i) 32 /\ drives (masked i) 32 (both (op (grant i)) (dup32 (send i))) /\
 drives (acc i) 32 (either (match i with O=>RV.lit 32 0|S j=>op (acc j) end) (op (masked i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Definition current st i k:=Z.testbit (word st (id (acc i))) k.
Section Gates.
Context {d st} (H:observed d st).
Lemma combine i : (i<8)%nat ->
 models d st 32 (op (masked i)) (fun k=>tag st i k && (lane st i && fire st)).
Proof.
 intro I. destruct (links _ I) as [A [B _]].
 exact (relay d st _ 32 _ _ H ltac:(lia) B (conjunction _ _ _ _ _ _ _
 (from_good d st 32 (op (grant i)) _ (PhysicalPc.get _ _ H _ _ _ _ A)) (fill32 _ _ (sent H i I)))).
Qed.
Lemma step i k : (i<8)%nat -> 0<=k<32 ->
 current st i k=(match i with O=>false|S j=>current st j k end) || (tag st i k && (lane st i && fire st)).
Proof.
 intros I K. destruct (links _ I) as [_ [_ M]].
 destruct i as [|i].
 - assert (Z0:models d st 32 (RV.lit 32 0) (fun _=>false)) by (exists 0;split;[reflexivity|intros;apply Z.bits_0]).
   exact (drive d st H _ 32 _ _ ltac:(lia) M (disjunction _ _ _ _ _ _ _ Z0 (combine _ I)) k K).
 - destruct (links i ltac:(lia)) as [_ [_ R]].
   exact (drive d st H _ 32 _ _ ltac:(lia) M (disjunction _ _ _ _ _ _ _
     (from_good d st 32 (op (acc i)) _ (PhysicalPc.get _ _ H _ _ _ _ (ReadZero.width_of _ _ _ R))) (combine _ I)) k K).
Qed.
Lemma contribution i k : (i<8)%nat -> 0<=k<32 ->
 (current st i k=true <-> exists b,(b<=i)%nat /\ accepted st b /\ tag st b k=true).
Proof.
 intros I K. induction i as [|i IH].
 - rewrite step by assumption. rewrite orb_false_l.
   unfold fire,accepted. repeat rewrite andb_true_iff. repeat rewrite negb_true_iff.
   split;[intro H0;exists O;split;[lia|tauto]|].
   intros [b [B C]]. replace b with O in C by lia. tauto.
 - rewrite step,orb_true_iff,IH by lia.
   assert (E:(tag st (S i) k && (lane st (S i) && fire st))=true <->
      accepted st (S i) /\ tag st (S i) k=true).
   { unfold fire,accepted. repeat rewrite andb_true_iff. repeat rewrite negb_true_iff. tauto. }
   rewrite E. split.
   + intros [[b [B C]]|D];[exists b|exists (S i)];split;[lia|assumption|lia|assumption].
   + intros [b [B C]]. destruct (Nat.eq_dec b (S i));[right;congruence|left;exists b;split;[lia|assumption]].
Qed.
Theorem complete k : 0<=k<32 ->
 (committed st k=true <-> exists i,(i<8)%nat /\ accepted st i /\ tag st i k=true).
Proof.
 intro K. change (current st 7 k=true <-> exists i,(i<8)%nat /\ accepted st i /\ tag st i k=true).
 rewrite contribution by lia. split;intros [i [I C]];exists i;split;[lia|assumption|lia|assumption].
Qed.
End Gates.
End StqFastTypeQBUnion.
