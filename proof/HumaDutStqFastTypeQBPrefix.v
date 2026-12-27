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
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBClear.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .

From Huma Require Import HumaDutStqFastTypeQBTime .
Module StqFastTypeQBPrefix.
Import StqFastTypeQBStage StqFastTypeQBStageBits StqFastTypeQBClear.
Definition dropped i:=nth i [(ReadZero.L 153892 539 297);(ReadZero.L 154521 579 589);(ReadZero.L 155173 584 859);(ReadZero.L 155849 586 124);(ReadZero.L 156604 619 259);(ReadZero.L 157285 620 647);(ReadZero.L 158011 621 737);(ReadZero.L 158595 623 111)] (ReadZero.L 0 0 0).
Definition prior i:=nth i [(ReadZero.L 132799 23 750);(ReadZero.L 153902 531 529);(ReadZero.L 154554 573 44);(ReadZero.L 155204 574 1041);(ReadZero.L 155874 577 152);(ReadZero.L 156627 579 590);(ReadZero.L 157310 584 860);(ReadZero.L 158039 586 125)] (ReadZero.L 0 0 0).
Definition grant i:=nth i [(ReadZero.L 153530 527 33);(ReadZero.L 154196 570 60);(ReadZero.L 154813 570 61);(ReadZero.L 155565 570 62);(ReadZero.L 156159 570 63);(ReadZero.L 156945 570 64);(ReadZero.L 157625 570 65);(ReadZero.L 158368 570 66)] (ReadZero.L 0 0 0).
Definition now st k:=Z.testbit (word st 236997) k.
Definition tag st i k:=Z.testbit (word st (id (grant i))) k.
Definition drop st i:=flag st (id (dropped i)).
Definition mask_before st i k:=Z.testbit (word st (id (prior i))) k.
Lemma muxes i : (i<8)%nat ->
 atwidth (dropped i) 1 /\ atwidth (prior i) 32 /\
 drives (new_decode i) 32 (VExprCond (op (dropped i)) (RV.lit 32 0) (op (prior i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma chain i : (i<7)%nat ->
 atwidth (grant i) 32 /\ drives (prior (S i)) 32 (VExprBinOp VBinBOr (op (prior i)) (op (grant i))).
Proof. intro I. do 7 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Section Gates.
Context {d st} (H:observed d st).
Lemma read i k : (i<8)%nat ->
 ticket st i k = if drop st i then false else mask_before st i k.
Proof.
 intro I. destruct (muxes _ I) as (A&B&T).
 pose proof (LoadLogic.mux d st H _ _ _ 32 _ _ _ _ 0 _ T ltac:(lia) (LoadLogic.tap_bit _ _ H _ _ _ A)
   (conj (A:=0<=0<2^32) ltac:(lia) eq_refl) (PhysicalPc.get d st H _ _ _ _ B)) as Z0.
 unfold ticket,drop. rewrite (MatchFtqBus.same _ _ _ _ _ Z0). destruct (flag _ _);[apply Z.bits_0|reflexivity].
Qed.
Lemma step i k : (i<7)%nat -> 0<=k<32 ->
 mask_before st (S i) k = mask_before st i k || tag st i k.
Proof.
 intros I K. destruct (chain i I) as [A T]. destruct (muxes i ltac:(lia)) as (_&B&_).
 exact (ExLoadBits.drive d st H _ 32 _ _ ltac:(lia) T
 (ExLoadBits.disjunction d st 32 _ _ _ _ (ExLoadBits.from_good d st 32 (op (prior i)) _ (PhysicalPc.get d st H _ _ _ _ B))
 (ExLoadBits.from_good d st 32 (op (grant i)) _ (PhysicalPc.get d st H _ _ _ _ A))) k K).
Qed.
Lemma inverted k : 0<=k<32 -> Z.testbit (word st 132791) k=negb (cleared st k).
Proof.
 intro I.
 pose proof (PhysicalPc.get d st H 236992 32 849 1020 ltac:(vm_compute;auto)) as A.
 exact (ExLoadBits.drive d st H (ReadZero.L 132791 5 884) 32
  (ExLoadBits.invert (RV.resize 32 (node 236992))) _ ltac:(lia) ltac:(vm_compute;reflexivity)
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
       (ExLoadBits.from_good d st 32 (node 236992) _ A))) k I).
Qed.
Lemma base k : 0<=k<32 -> mask_before st O k = now st k && negb (cleared st k).
Proof.
 intro K. rewrite <-inverted by lia.
 exact (ExLoadBits.drive d st H (prior O) 32 (VExprBinOp VBinBAnd (node 236997) (node 132791)) _ ltac:(lia)
 ltac:(vm_compute;reflexivity)
 (ExLoadBits.conjunction d st 32 _ _ _ _
 (ExLoadBits.from_good d st 32 (node 236997) _ (PhysicalPc.get d st H 236997 32 849 1025 ltac:(vm_compute;auto)))
 (ExLoadBits.from_good d st 32 (node 132791) _ (PhysicalPc.get d st H 132791 32 5 884 ltac:(vm_compute;auto)))) k K).
Qed.
Lemma prefix i k : (i<8)%nat -> 0<=k<32 ->
 (mask_before st i k=true <-> (now st k=true /\ cleared st k=false) \/ exists b,(b<i)%nat /\ tag st b k=true).
Proof.
 intros I K. induction i as [|i IH].
 - rewrite (base _ K),andb_true_iff,negb_true_iff.
   split;[tauto|intros [A|[b [B _]]];[assumption|lia]].
 - rewrite step,orb_true_iff,IH by lia.
   split.
   + intros [[A|[b [B C]]]|D];[tauto|right;exists b|right;exists i];split;auto;lia.
   + intros [A|[b [B C]]];[tauto|]. destruct (Nat.eq_dec b i).
     * subst;tauto.
     * left;right. exists b. split;auto;lia.
Qed.
Lemma born i k : (i<8)%nat -> 0<=k<32 -> cleared st k=false ->
 (ticket st i k=true <-> drop st i=false /\ (now st k=true \/ exists b,(b<i)%nat /\ tag st b k=true)).
Proof.
 intros I K C. rewrite read by assumption. destruct (drop _ _).
 - split;[discriminate|intros [A _];discriminate].
 - rewrite (prefix _ _ I K),C. tauto.
Qed.
End Gates.
End StqFastTypeQBPrefix.
