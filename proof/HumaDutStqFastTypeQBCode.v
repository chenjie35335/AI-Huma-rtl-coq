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
From Huma Require Import HumaDutStqFastTypeQBNowEdge .
From Huma Require Import HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBGrantPins.
From Huma Require Import HumaDutStqFastTypeQBSlots HumaDutWbRobMask HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBRankPins HumaDutNpcNextCond.
From Huma Require Import HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBFire.
From Huma Require Import HumaDutStqFastTypeQBSelection HumaDutPtwNextOneHot.
From Huma Require Import HumaDutStqFastTypeQBOne HumaDutStqFastTypeQBUnion HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBEncode .
From Huma Require Import HumaDutStqFastTypeQBCodePins .
Module StqFastTypeQBCode.
Import StqFastTypeQBPrefix StqFastTypeQBEncode StqFastTypeQBCodePins.
Definition id_at st i:=word st (id (encoded i)).
Definition pattern st i k:=forall n,0<n<32 -> tag st i n=(k=?n).
Definition upto k n:=if k <=? n then k else 0.
Lemma combine k n : Z.lor (upto k n) (if k=?n+1 then n+1 else 0)=upto k (n+1).
Proof.
 unfold upto. destruct (Z.eqb_spec k (n+1)).
 - subst. rewrite (proj2 (Z.leb_gt (n+1) n) ltac:(lia)). rewrite Z.leb_refl,Z.lor_0_l. reflexivity.
 - rewrite Z.lor_0_r. destruct (Z.leb_spec k n),(Z.leb_spec k (n+1));lia.
Qed.
Section Logic.
Context {d st} (H:observed d st).
Lemma step p a b x y : drives p 5 (VExprBinOp VBinBOr a b) -> good d st 5 a x ->
 good d st 5 b y -> 0<=Z.lor x y<2^5 -> good d st 5 (op p) (Z.lor x y).
Proof.
 intros R [X A] [Y C] P.
 split;[exact P|]. apply (compute _ _ H _ _ _ _ _ _ R). apply Pack.resize_same;[lia|exact P|].
 unfold ev in A,C |- *. cbn [evalExpr]. rewrite A,C.
 change (value 5 (Z.lor ((x mod 2^5) mod 2^5) ((y mod 2^5) mod 2^5)) =
   value 5 (Z.lor x y)).
 now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma stage i k n : (i<8)%nat -> 0<=k<32 -> pattern st i k -> (n<30)%nat ->
 good d st 5 (op (acc i n)) (upto k (Z.of_nat n+2)).
Proof.
 intros I K P. induction n as [n IH] using (well_founded_induction lt_wf). intro N.
 assert (A:good d st 5 (earlier i n) (upto k (Z.of_nat n+1))).
 { destruct n as [|m].
   - pose proof (StqFastTypeQBEncode.selected _ _ i 1 H I ltac:(lia)) as V.
     rewrite P in V by lia. change (good d st 5 (piece_at i 1) (if k=?1 then 1 else 0)) in V.
     change (good d st 5 (piece_at i 1) (upto k 1)).
     unfold upto. destruct (Z.eqb_spec k 1),(Z.leb_spec k 1);try lia;
      first [exact V|replace k with 1 by lia;exact V|replace k with 0 by lia;exact V].
   - change (good d st 5 (op (acc i m)) (upto k (Z.of_nat (S m)+1))).
     replace (Z.of_nat (S m)+1) with (Z.of_nat m+2) by lia. apply IH;lia. }
 pose proof (StqFastTypeQBEncode.selected _ _ i (S (S n)) H I ltac:(lia)) as B.
 rewrite P in B by lia.
 replace (Z.of_nat (S (S n))) with (Z.of_nat n+1+1) in B by lia.
 replace (Z.of_nat n+2) with (Z.of_nat n+1+1) by lia. rewrite <- combine.
 apply (step _ _ _ _ _ (pins _ _ I N) A B). rewrite combine. unfold upto. destruct (_<=?_);lia.
Qed.
Lemma decoded i k : (i<8)%nat -> 0<=k<32 -> pattern st i k -> id_at st i=k.
Proof.
 intros I K P. unfold id_at. rewrite last by assumption.
 pose proof (stage _ _ 29 I K P ltac:(lia)) as V.
 rewrite (MatchFtqBus.same _ _ _ _ _ V). unfold upto. destruct (Z.leb_spec k (Z.of_nat 29+2));lia.
Qed.
Theorem identifies i k : (i<8)%nat -> 0<k<32 ->
 (tag st i k=true <-> id_at st i=k).
Proof.
 intros I K. split.
 - intro T. apply decoded;[assumption|lia|]. intros n N.
   destruct (Z.eqb_spec k n) as [Eq|Ne];[subst;assumption|].
   destruct (tag st i n) eqn:V;[|reflexivity].
   exfalso. apply Ne. exact (StqFastTypeQBOne.one _ _ i k n H I ltac:(lia) ltac:(lia) T V).
 - intro E. destruct (existsb (fun j=>tag st i (Z.of_nat j)) (seq 1 31)) eqn:T.
   + apply existsb_exists in T. destruct T as [j [J Y]]. apply in_seq in J.
     assert (W:id_at st i=Z.of_nat j).
     { apply decoded;[assumption|lia|]. intros n N.
       destruct (Z.eqb_spec (Z.of_nat j) n) as [U|U];[subst;assumption|].
       destruct (tag st i n) eqn:V;[|reflexivity].
       exfalso. apply U. exact (StqFastTypeQBOne.one _ _ i (Z.of_nat j) n H I ltac:(lia) ltac:(lia) Y V). }
     rewrite <-E,W. exact Y.
   + assert (W:id_at st i=0).
     { apply decoded;[assumption|lia|]. intros n N. rewrite (proj2 (Z.eqb_neq 0 n) ltac:(lia)).
       destruct (tag st i n) eqn:V;[|reflexivity].
       exfalso. apply Bool.diff_true_false. rewrite <-T. symmetry. apply existsb_exists.
       exists (Z.to_nat n). split;[apply in_seq;lia|rewrite Z2Nat.id by lia;exact V]. }
     lia.
Qed.
End Logic.
End StqFastTypeQBCode.
