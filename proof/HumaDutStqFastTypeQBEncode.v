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
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .

From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge .

From Huma Require Import HumaDutWbRobMask HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutNpcNextCond.

From Huma Require Import HumaDutPtwNextOneHot.
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutReclaim.
Module StqFastTypeQBEncode.
Import StqFastTypeQBPrefix.
Inductive piece:=Blank (w:Z)|Single|Pair (a b:piece).
Fixpoint width t:=match t with Blank w=>w | Single=>1 | Pair a b=>width a+width b end.
Fixpoint valid t:=match t with Blank w=>0<?w|Single=>true
 | Pair a b=>valid a && valid b && (width b <? 2^32) end.
Fixpoint render e t:=match t with Blank w=>RV.lit w 0|Single=>e
 | Pair a b=>join (width a+width b) (width b) (render e a) (render e b) end.
Fixpoint number (v:bool) t:=match t with Blank _=>0 |Single=>Z.b2z v
 |Pair a b=>LoadLogic.parts (number v a) (number v b) (width a) (width b) end.
Definition bits n:=nth n [Blank 5;
 (Pair (Blank 4) Single);
 (Pair (Blank 3) (Pair Single (Blank 1)));
 (Pair (Blank 3) (Pair Single Single));
 (Pair (Blank 2) (Pair Single (Blank 2)));
 (Pair (Pair (Blank 2) Single) (Pair (Blank 1) Single));
 (Pair (Pair (Blank 2) Single) (Pair Single (Blank 1)));
 (Pair (Pair (Blank 2) Single) (Pair Single Single));
 (Pair (Blank 1) (Pair Single (Blank 3)));
 (Pair (Pair (Blank 1) Single) (Pair (Blank 2) Single));
 (Pair (Blank 1) (Pair (Pair Single (Blank 1)) (Pair Single (Blank 1))));
 (Pair (Blank 1) (Pair (Pair Single (Blank 1)) (Pair Single Single)));
 (Pair (Pair (Blank 1) Single) (Pair Single (Blank 2)));
 (Pair (Blank 1) (Pair (Pair Single Single) (Pair (Blank 1) Single)));
 (Pair (Blank 1) (Pair (Pair Single Single) (Pair Single (Blank 1))));
 (Pair (Blank 1) (Pair (Pair Single Single) (Pair Single Single)));
 (Pair Single (Blank 4));
 (Pair Single (Pair (Blank 3) Single));
 (Pair (Pair Single (Blank 2)) (Pair Single (Blank 1)));
 (Pair (Pair Single (Blank 2)) (Pair Single Single));
 (Pair (Pair Single (Blank 1)) (Pair Single (Blank 2)));
 (Pair Single (Pair (Pair (Blank 1) Single) (Pair (Blank 1) Single)));
 (Pair Single (Pair (Pair (Blank 1) Single) (Pair Single (Blank 1))));
 (Pair Single (Pair (Pair (Blank 1) Single) (Pair Single Single)));
 (Pair Single (Pair Single (Blank 3)));
 (Pair (Pair Single Single) (Pair (Blank 2) Single));
 (Pair Single (Pair (Pair Single (Blank 1)) (Pair Single (Blank 1))));
 (Pair Single (Pair (Pair Single (Blank 1)) (Pair Single Single)));
 (Pair (Pair Single Single) (Pair Single (Blank 2)));
 (Pair Single (Pair (Pair Single Single) (Pair (Blank 1) Single)));
 (Pair Single (Pair (Pair Single Single) (Pair Single (Blank 1))));
 (Pair Single (Pair (Pair Single Single) (Pair Single Single)))] (Blank 5).
Lemma checked n : (n<32)%nat ->
 valid (bits n)=true /\ width (bits n)=5 /\ number true (bits n)=Z.of_nat n /\ number false (bits n)=0.
Proof. intro N. do 32 (destruct n;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma positive t : valid t=true -> 0<width t.
Proof.
 induction t;cbn [width valid];[apply Z.ltb_lt|lia|].
 rewrite !andb_true_iff. intros [[A B] C]. specialize (IHt1 A);specialize (IHt2 B);lia.
Qed.
Lemma build d st e b t : ev d st e=value 1 (Z.b2z b) -> valid t=true ->
 ev d st (render e t)=value (width t) (number b t).
Proof.
 intro E. induction t;cbn [valid render width number];intro V;[reflexivity|assumption|].
 rewrite !andb_true_iff,Z.ltb_lt in V. destruct V as [[A B] C].
 exact (join_value d st _ _ _ _ _ _ (positive _ A) (conj (positive _ B) C) (IHt1 A) (IHt2 B)).
Qed.
Definition source i n:=tap_expr 1 (Tap (id (grant i)) 32 (Some (Z.of_nat n)) (page (grant i)) (idx (grant i))).
Definition piece_at i n:=render (source i n) (bits n).
Lemma selected d st i n : observed d st -> (i<8)%nat -> (n<32)%nat ->
 good d st 5 (piece_at i n) (if tag st i (Z.of_nat n) then Z.of_nat n else 0).
Proof.
 intros H I N. destruct (StqFastTypeQBUnion.links _ I) as [A _].
 assert (P:proper 1 (Tap (id (grant i)) 32 (Some (Z.of_nat n)) (page (grant i)) (idx (grant i)))) by
   (split;[exact A|cbn [offset size];lia]).
 destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
 change (0<=bitSlice (word st (id (grant i))) (Z.of_nat n) (Z.of_nat n+1)<2) in R.
 assert (X:ev d st (source i n)=value 1 (Z.b2z (tag st i (Z.of_nat n)))).
 { unfold tag. rewrite <-Reclaim.extract by lia.
   replace (Z.b2z (bitSlice (word st (id (grant i))) (Z.of_nat n) (Z.of_nat n+1) =? 1))
     with (bitSlice (word st (id (grant i))) (Z.of_nat n) (Z.of_nat n+1)).
   - exact T.
   - destruct (Z.eqb_spec (bitSlice (word st (id (grant i))) (Z.of_nat n) (Z.of_nat n+1)) 1);cbn [Z.b2z];lia. }
 destruct (checked _ N) as [V [W [B C]]]. pose proof (build _ _ _ _ _ X V) as Y.
 rewrite W in Y. destruct (tag _ _ _);split;try lia;[rewrite B in Y|rewrite C in Y];exact Y.
Qed.
End StqFastTypeQBEncode.
