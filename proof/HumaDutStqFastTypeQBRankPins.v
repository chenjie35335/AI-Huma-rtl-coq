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
Module StqFastTypeQBRankPins.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBGrantTree StqFastTypeQBGrantPins.
Definition which i j:=nth j (nth i [
  [(ReadZero.L 153316 123 517);(ReadZero.L 153337 123 518);(ReadZero.L 153361 123 519);(ReadZero.L 153390 123 520);(ReadZero.L 153404 123 521);(ReadZero.L 153421 123 522);(ReadZero.L 153446 123 523);(ReadZero.L 153466 123 524)];
  [(ReadZero.L 153961 527 34);(ReadZero.L 153975 527 35);(ReadZero.L 153988 527 36);(ReadZero.L 154002 527 37);(ReadZero.L 154029 527 38);(ReadZero.L 154048 527 39);(ReadZero.L 154061 527 40);(ReadZero.L 154071 527 41)];
  [(ReadZero.L 154676 527 42);(ReadZero.L 154687 527 43);(ReadZero.L 154699 527 44);(ReadZero.L 154704 527 45);(ReadZero.L 154710 527 46);(ReadZero.L 154730 527 47);(ReadZero.L 154741 527 48);(ReadZero.L 154752 527 49)];
  [(ReadZero.L 155320 527 50);(ReadZero.L 155336 527 51);(ReadZero.L 155359 527 52);(ReadZero.L 155382 527 53);(ReadZero.L 155409 527 54);(ReadZero.L 155433 527 55);(ReadZero.L 155463 527 56);(ReadZero.L 155473 527 57)];
  [(ReadZero.L 155978 527 58);(ReadZero.L 155994 527 59);(ReadZero.L 156014 527 60);(ReadZero.L 156030 527 61);(ReadZero.L 156048 527 62);(ReadZero.L 156069 527 63);(ReadZero.L 156090 527 64);(ReadZero.L 156106 527 65)];
  [(ReadZero.L 156731 527 66);(ReadZero.L 156736 527 67);(ReadZero.L 156765 527 68);(ReadZero.L 156782 527 69);(ReadZero.L 156808 527 70);(ReadZero.L 156813 527 71);(ReadZero.L 156817 527 72);(ReadZero.L 156839 527 73)];
  [(ReadZero.L 157408 527 74);(ReadZero.L 157425 527 75);(ReadZero.L 157442 527 76);(ReadZero.L 157460 527 77);(ReadZero.L 157475 527 78);(ReadZero.L 157486 527 79);(ReadZero.L 157499 527 80);(ReadZero.L 157519 527 81)];
  [(ReadZero.L 158134 527 82);(ReadZero.L 158151 527 83);(ReadZero.L 158168 527 84);(ReadZero.L 158185 527 85);(ReadZero.L 158202 527 86);(ReadZero.L 158214 527 87);(ReadZero.L 158230 527 88);(ReadZero.L 158247 527 89)]] []) (ReadZero.L 0 0 0).
Definition adders i j:=nth j (nth i [
  [(ReadZero.L 203085 0 481);(ReadZero.L 203086 16 640);(ReadZero.L 203087 67 392);(ReadZero.L 203088 102 716);(ReadZero.L 203089 107 121);(ReadZero.L 203090 113 77);(ReadZero.L 203091 117 533);(ReadZero.L 203092 120 236)];
  [(ReadZero.L 153936 511 95);(ReadZero.L 153939 513 176);(ReadZero.L 153940 517 209);(ReadZero.L 153941 519 35);(ReadZero.L 153942 521 158);(ReadZero.L 153943 523 20);(ReadZero.L 153944 524 254);(ReadZero.L 153945 525 170)];
  [(ReadZero.L 154611 511 96);(ReadZero.L 154614 513 177);(ReadZero.L 154623 517 210);(ReadZero.L 154631 519 36);(ReadZero.L 154640 521 159);(ReadZero.L 154650 523 21);(ReadZero.L 154657 524 255);(ReadZero.L 154666 525 171)];
  [(ReadZero.L 155254 511 97);(ReadZero.L 155262 513 178);(ReadZero.L 155267 517 211);(ReadZero.L 155276 519 37);(ReadZero.L 155281 521 160);(ReadZero.L 155284 523 22);(ReadZero.L 155290 524 256);(ReadZero.L 155295 525 172)];
  [(ReadZero.L 155908 511 98);(ReadZero.L 155914 513 179);(ReadZero.L 155920 517 212);(ReadZero.L 155925 519 38);(ReadZero.L 155932 521 161);(ReadZero.L 155938 523 23);(ReadZero.L 155946 524 257);(ReadZero.L 155955 525 173)];
  [(ReadZero.L 156669 511 99);(ReadZero.L 156675 513 180);(ReadZero.L 156681 517 213);(ReadZero.L 156687 519 39);(ReadZero.L 156691 521 162);(ReadZero.L 156694 523 24);(ReadZero.L 156705 524 258);(ReadZero.L 156715 525 174)];
  [(ReadZero.L 157349 511 100);(ReadZero.L 157355 513 181);(ReadZero.L 157361 517 214);(ReadZero.L 157367 519 40);(ReadZero.L 157373 521 163);(ReadZero.L 157379 523 25);(ReadZero.L 157384 524 259);(ReadZero.L 157390 525 175)];
  [(ReadZero.L 158076 511 101);(ReadZero.L 158082 513 182);(ReadZero.L 158088 517 215);(ReadZero.L 158094 519 41);(ReadZero.L 158100 521 164);(ReadZero.L 158106 523 26);(ReadZero.L 158112 524 260);(ReadZero.L 158118 525 176)]] []) (ReadZero.L 0 0 0).
Definition data i j := match j with O=>RV.lit 4 0|S h=>op (adders i h) end.
Definition term i j := if Nat.ltb j i then join 4 1 (RV.lit 3 0) (op (branches j)) else RV.lit 4 0.
Definition test i j := match j with O=>VExprUniOp VUniNot (op (adders i 7))|S _=>
 VExprBinOp VBinEq (op (adders i 7)) (RV.lit 4 (Z.of_nat j)) end.
Definition pages:=[0;16;67;102;107;113;117;120;123;511;513;517;519;521;523;524;525;527]%nat.
Definition verified f i j:=
 driven f (adders i j) 4 (VExprBinOp VBinAdd (data i j) (term i j)) &&
 driven f (which i j) 1 (test i j).
Lemma all : (let f:=WbRobMask.cache pages in forallb (fun i=>forallb (verified f i) (seq 0 8)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i j : (i<8)%nat -> (j<8)%nat ->
 drives (adders i j) 4 (VExprBinOp VBinAdd (data i j) (term i j)) /\
 drives (which i j) 1 (test i j).
Proof.
 intros I J. pose proof all as X. cbv zeta in X.
 apply forallb_forall with (x:=i) in X;[|apply in_seq;lia].
 apply forallb_forall with (x:=j) in X;[|apply in_seq;lia].
 unfold verified in X. rewrite andb_true_iff in X. destruct X as [A B].
 exact (conj (sound pages _ _ _ A) (sound pages _ _ _ B)).
Qed.
Fixpoint inputs_of t := match t with
 | Gate _ a _ b => [(a,b)]
 | Join _ l r => inputs_of l ++ inputs_of r
 end.
Lemma layout i : (i<8)%nat -> inputs_of (path i)=map (fun j=>(StqFastTypeQBSlots.alloc j,which i j)) (seq 0 8).
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Lemma verified_lane i : (i<8)%nat -> root (path i)=grant i /\ atwidth (branches i) 1 /\
 check (WbRobMask.cache StqFastTypeQBGrantPins.pages) (branches i) (path i)=true.
Proof.
 intro I. pose proof StqFastTypeQBGrantPins.all as X. cbv zeta in X.
 apply forallb_forall with (x:=i) in X;[|apply in_seq;lia].
 unfold StqFastTypeQBGrantPins.verified in X. rewrite !andb_true_iff in X.
 destruct X as [[_ B] C]. split;[do 8 (destruct i;[reflexivity|]);lia|].
 exact (conj (ReadZero.width_of _ _ _ (sound _ _ _ _ B)) C).
Qed.
End StqFastTypeQBRankPins.
