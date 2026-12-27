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
Module StqFastTypeQBRank.
Import StqFastTypeQBRankPins StqFastTypeQBGrantPins.
Definition branch st j:=flag st (id (branches j)).
Definition rank st i:=RobTally.tally (branch st) i.
Section Logic.
Context {d st} (H:observed d st).
Lemma add4 l a b x y : drives l 4 (VExprBinOp VBinAdd a b) ->
 good d st 4 a x -> good d st 4 b y -> x+y<16 -> good d st 4 (op l) (x+y).
Proof.
 intros T [X A] [Y B] L. assert (V:0<=x+y<2^4) by lia.
 split;[assumption|]. apply (compute _ _ H _ _ _ _ _ _ T). apply resize_same;[lia|exact V|].
 unfold ev. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
 change (Sret (HMapBits (szBAdd (Build_SZ x 4 false) (Build_SZ y 4 false))) = value 4 (x+y)).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof]. rewrite Z.max_id.
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
Qed.
Lemma operand i j : (j<8)%nat ->
 good d st 4 (term i j) (if Nat.ltb j i then Z.b2z (branch st j) else 0).
Proof.
 intro J. unfold term. destruct (Nat.ltb j i);[|split;[lia|reflexivity]].
 destruct (verified_lane _ J) as [_ [A _]].
 pose proof (tap_bit _ _ H _ _ _ A) as V.
 pose proof (join_value d st 3 1 (RV.lit 3 0) (op (branches j)) 0 (Z.b2z (branch st j))
  ltac:(lia) ltac:(lia) eq_refl V) as X.
 destruct (branch st j);split;try exact X;cbn;lia.
Qed.
Lemma partial i j : (i<8)%nat -> (j<8)%nat ->
 good d st 4 (op (adders i j)) (rank st (Nat.min i (S j))).
Proof.
 intros I J. induction j as [|j IH].
 - destruct i;[split;[change (0<=0<16);lia|]|].
   + exact (proj2 (add4 _ _ _ 0 0 (proj1 (pins _ _ I J)) (conj (A:=0<=0<2^4) ltac:(lia) eq_refl)
      (operand O O J) ltac:(lia))).
   + rewrite Nat.min_r by lia. exact (add4 _ _ _ 0 _ (proj1 (pins _ _ I J)) (conj (A:=0<=0<2^4) ltac:(lia) eq_refl)
      (operand (S i) O J) ltac:(cbn [Nat.ltb];destruct (branch st O);cbn;lia)).
 - assert (E: rank st (Nat.min i (S (S j)))=
      rank st (Nat.min i (S j)) + (if Nat.ltb (S j) i then Z.b2z (branch st (S j)) else 0)).
   { destruct (Nat.ltb (S j) i) eqn:M.
     + apply Nat.ltb_lt in M. rewrite !Nat.min_r by lia. reflexivity.
     + apply Nat.ltb_ge in M. rewrite !Nat.min_l by lia. lia. }
   rewrite E. apply (add4 _ _ _ _ _ (proj1 (pins _ _ I J)) (IH ltac:(lia)) (operand i (S j) J)).
   rewrite <- E. unfold rank. pose proof (RobTally.range (branch st) (Nat.min i (S (S j)))). lia.
Qed.
Lemma comparison i j : (i<8)%nat -> (j<8)%nat ->
 flag st (id (which i j))=true -> rank st i=Z.of_nat j.
Proof.
 intros I J. pose proof (partial i 7 I ltac:(lia)) as P. rewrite Nat.min_l in P by lia.
 pose proof (proj2 (pins _ _ I J)) as D.
 assert (G:PhysicalGuard.read d st (id (which i j)) (rank st i =? Z.of_nat j)).
 { destruct j.
   - exact (NpcNextCond.iszero d st H _ _ _ _ 4 _ D P).
   - exact (NpcNextCond.equal d st H _ _ _ _ 4 _ (Z.of_nat (S j)) D ltac:(lia) P). }
 rewrite (ReadRoute.bit_value _ _ _ _ G). apply Z.eqb_eq.
Qed.
End Logic.
End StqFastTypeQBRank.
