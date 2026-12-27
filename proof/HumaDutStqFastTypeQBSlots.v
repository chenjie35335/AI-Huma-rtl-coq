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
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge .
From Huma Require Import HumaDutStqFastTypeQBFree.
Module StqFastTypeQBSlots.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBNow StqFastTypeQBFree.
Definition alloc i:=nth i [(ReadZero.L 153015 96 76);(ReadZero.L 153066 122 164);(ReadZero.L 153088 156 296);(ReadZero.L 153103 167 95);(ReadZero.L 153139 197 64);(ReadZero.L 153147 247 386);(ReadZero.L 153172 268 157);(ReadZero.L 153204 278 708)] (ReadZero.L 0 0 0).
Definition avail i:=nth i [(ReadZero.L 236998 849 1026);(ReadZero.L 153041 109 1078);(ReadZero.L 153076 129 805);(ReadZero.L 153093 160 389);(ReadZero.L 153123 191 86);(ReadZero.L 153144 217 167);(ReadZero.L 153156 251 358);(ReadZero.L 153185 269 648)] (ReadZero.L 0 0 0).
Definition negative i:=nth i [(ReadZero.L 153031 105 286);(ReadZero.L 153068 124 278);(ReadZero.L 153092 157 283);(ReadZero.L 153116 190 109);(ReadZero.L 153143 198 163);(ReadZero.L 153148 250 412);(ReadZero.L 153181 268 531)] (ReadZero.L 0 0 0).
Definition low i:=nth i [(ReadZero.L 153007 57 153);(ReadZero.L 153064 119 190);(ReadZero.L 153079 133 542);(ReadZero.L 153102 162 372);(ReadZero.L 153133 196 25);(ReadZero.L 153146 246 121);(ReadZero.L 153169 267 734);(ReadZero.L 153197 277 146)] (ReadZero.L 0 0 0).
Definition pool st i k:=Z.testbit (word st (id (avail i))) k.
Definition selected st i k:=Z.testbit (word st (id (alloc i))) k.
Lemma links i : (i<8)%nat -> atwidth (low i) 32 /\ atwidth (avail i) 32 /\
 drives (alloc i) 32 (both (op (avail i)) (op (low i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma chain i : (i<7)%nat ->
 drives (negative i) 32 (invert (RV.resize 32 (op (alloc i)))) /\
 drives (avail (S i)) 32 (both (op (avail i)) (op (negative i))).
Proof. intro I. do 7 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Section Circuit.
Context {d st} (H:observed d st).
Lemma use i k : (i<8)%nat -> 0<=k<32 -> selected st i k=true -> pool st i k=true.
Proof.
 intros I K T. destruct (links _ I) as (A&B&D).
 pose proof (drive d st H _ 32 _ _ ltac:(lia) D (conjunction _ _ _ _ _ _ _
   (from_good d st 32 (op (avail i)) _ (PhysicalPc.get _ _ H _ _ _ _ B))
   (from_good d st 32 (op (low i)) _ (PhysicalPc.get _ _ H _ _ _ _ A))) k K) as E.
 unfold selected in T. unfold test in E. rewrite E in T. exact (proj1 (proj1 (andb_true_iff _ _) T)).
Qed.
Lemma drop i k : (i<7)%nat -> 0<=k<32 -> pool st (S i) k=pool st i k && negb (selected st i k).
Proof.
 intros I K. destruct (links i ltac:(lia)) as [_ [A D]]. destruct (chain i I) as [X Y].
 pose proof (relay d st _ 32 _ _ H ltac:(lia) X (ExLoadBits.inverted _ _ _ _ _
  (sized d st 32 _ _ ltac:(lia) (from_good d st 32 (op (alloc i)) _
    (PhysicalPc.get d st H _ _ _ _ (ReadZero.width_of _ _ _ D)))))) as G.
 exact (drive d st H _ 32 _ _ ltac:(lia) Y (conjunction _ _ _ _ _ _ _
  (from_good d st 32 (op (avail i)) _ (PhysicalPc.get d st H _ _ _ _ A)) G) k K).
Qed.
Lemma subset i j k : (i<=j<8)%nat -> 0<=k<32 -> pool st j k=true -> pool st i k=true.
Proof.
 intros [L U] K. induction L as [|j L IH];[auto|].
 rewrite drop,andb_true_iff by lia. intros [Y _]. apply IH;[lia|assumption].
Qed.
Lemma from_free i k : (i<8)%nat -> 0<=k<32 -> selected st i k=true -> free st k=true.
Proof. intros I K A. exact (subset O i k ltac:(lia) K (use i k I K A)). Qed.
Lemma unique i j k : (i<8)%nat -> (j<8)%nat -> 0<=k<32 -> selected st i k=true -> selected st j k=true -> i=j.
Proof.
 intros I J K A B. destruct (Nat.lt_trichotomy i j) as [X|[X|X]];[|assumption|].
 - pose proof (subset (S i) j k ltac:(lia) K (use j k J K B)) as T.
   rewrite drop,A,andb_false_r in T by lia. discriminate T.
 - pose proof (subset (S j) i k ltac:(lia) K (use i k I K A)) as T.
   rewrite drop,B,andb_false_r in T by lia. discriminate T.
Qed.
End Circuit.
Lemma exclusive start env s j k :
 DutTrace.legal start env s (S j) -> 0<=k<32 ->
 free (fst (s (S j))) k=true -> now (fst (s (S j))) k=false.
Proof.
 intros L K. induction j as [|j IH].
 - rewrite (StqFastTypeQBNowEdge.edge _ _ _ _ _ L K),(MatchPipeEdge.begin_reset _ _ _ _ L). auto.
 - specialize (IH (DutEdge.previous _ _ _ _ L)).
   rewrite (StqFastTypeQBNowEdge.edge _ _ _ _ _ L K),(StqFastTypeQBFree.edge _ _ _ _ _ L K).
   destruct (powered _);[|auto]. set (st:=fst (s (S j))) in *.
   unfold StqFastTypeQBNowEdge.update,StqFastTypeQBFree.update.
   destruct (flag st 89879);[auto|].
   clear -IH. remember (active k && StqFastTypeQBClear.cleared st k) as c. remember (active k && (now st k && negb (checkpoint st k))) as y. clear Heqc Heqy. destruct (free st k),(now st k);[specialize (IH eq_refl);discriminate IH| | |];destruct c,y;
   destruct (flag st 236994),(committed st k);cbn;intros E;first [reflexivity|discriminate E].
Qed.
End StqFastTypeQBSlots.
