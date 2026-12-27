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
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQCutTag HumaDutReclaim.
Module StqFastTypeQBCpRead.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBFire StqFastTypeQBGrantTree.
Definition acc i:=nth i [(ReadZero.L 165497 59 199);(ReadZero.L 165511 100 191);(ReadZero.L 165524 106 79);(ReadZero.L 165532 110 397);(ReadZero.L 165539 116 190);(ReadZero.L 165552 119 514);(ReadZero.L 165559 122 573);(ReadZero.L 165567 125 130);(ReadZero.L 165576 129 1037);(ReadZero.L 165587 132 58);(ReadZero.L 165592 133 688);(ReadZero.L 165609 156 405);(ReadZero.L 165629 158 109);(ReadZero.L 165641 160 506);(ReadZero.L 165661 161 547);(ReadZero.L 165677 162 440);(ReadZero.L 165690 168 39);(ReadZero.L 165702 190 193);(ReadZero.L 165714 191 175);(ReadZero.L 165722 193 472);(ReadZero.L 165725 196 127);(ReadZero.L 165733 197 145);(ReadZero.L 165746 198 225);(ReadZero.L 165759 217 283);(ReadZero.L 165777 221 815);(ReadZero.L 165799 246 245);(ReadZero.L 165811 249 16);(ReadZero.L 165832 250 550);(ReadZero.L 165848 253 16);(ReadZero.L 165854 266 481);(ReadZero.L 165867 267 795);(ReadZero.L 165873 268 217)] (ReadZero.L 0 0 0).
Definition gate i:=nth i [(ReadZero.L 165497 59 199);(ReadZero.L 165510 59 200);(ReadZero.L 165518 59 201);(ReadZero.L 165525 59 202);(ReadZero.L 165538 59 203);(ReadZero.L 165546 59 204);(ReadZero.L 165553 59 205);(ReadZero.L 165564 59 206);(ReadZero.L 165574 59 207);(ReadZero.L 165581 59 208);(ReadZero.L 165588 59 209);(ReadZero.L 165600 59 210);(ReadZero.L 165619 59 211);(ReadZero.L 165638 59 212);(ReadZero.L 165650 59 213);(ReadZero.L 165668 59 214);(ReadZero.L 165685 59 215);(ReadZero.L 165694 59 216);(ReadZero.L 165707 59 217);(ReadZero.L 165720 59 218);(ReadZero.L 165723 60 0);(ReadZero.L 165728 60 1);(ReadZero.L 165739 60 2);(ReadZero.L 165756 60 3);(ReadZero.L 165766 60 4);(ReadZero.L 165788 60 5);(ReadZero.L 165806 60 6);(ReadZero.L 165821 60 7);(ReadZero.L 165841 60 8);(ReadZero.L 165850 60 9);(ReadZero.L 165857 60 10);(ReadZero.L 165872 60 11)] (ReadZero.L 0 0 0).
Definition bank i:=nth i [(ReadZero.L 236968 849 996);(ReadZero.L 236979 849 1007);(ReadZero.L 236982 849 1010);(ReadZero.L 236983 849 1011);(ReadZero.L 236984 849 1012);(ReadZero.L 236985 849 1013);(ReadZero.L 236986 849 1014);(ReadZero.L 236987 849 1015);(ReadZero.L 236988 849 1016);(ReadZero.L 236958 849 986);(ReadZero.L 236959 849 987);(ReadZero.L 236960 849 988);(ReadZero.L 236961 849 989);(ReadZero.L 236962 849 990);(ReadZero.L 236963 849 991);(ReadZero.L 236964 849 992);(ReadZero.L 236965 849 993);(ReadZero.L 236966 849 994);(ReadZero.L 236967 849 995);(ReadZero.L 236969 849 997);(ReadZero.L 236970 849 998);(ReadZero.L 236971 849 999);(ReadZero.L 236972 849 1000);(ReadZero.L 236973 849 1001);(ReadZero.L 236974 849 1002);(ReadZero.L 236975 849 1003);(ReadZero.L 236976 849 1004);(ReadZero.L 236977 849 1005);(ReadZero.L 236978 849 1006);(ReadZero.L 236980 849 1008);(ReadZero.L 236981 849 1009)] (ReadZero.L 0 0 0).
Definition pages:list nat:=[59;60;100;106;110;116;119;122;125;129;132;133;156;158;160;161;162;168;190;191;193;196;197;198;217;221;246;249;250;253;266;267;268;849]%nat.
Definition selected i:=tap_expr 1 (Tap 165934 32 (Some (Z.of_nat i)) 14 707).
Definition check f j:=let i:=S j in
 widthb f (bank j) 32 && widthb f (acc j) 32 &&
 driven f (gate i) 32 (both (op (bank j)) (dup32 (selected i))) &&
 driven f (acc i) 32 (either (op (acc j)) (op (gate i))).
Lemma all : (let f:=WbRobMask.cache pages in forallb (check f) (seq 0 31))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins j : (j<31)%nat -> atwidth (bank j) 32 /\ atwidth (acc j) 32 /\
 drives (gate (S j)) 32 (both (op (bank j)) (dup32 (selected (S j)))) /\
 drives (acc (S j)) 32 (either (op (acc j)) (op (gate (S j)))).
Proof.
 intros J. pose proof all as X. cbv zeta in X.
 apply forallb_forall with (x:=j) in X;[|apply in_seq;lia].
 unfold check in X. cbv zeta in X. rewrite !andb_true_iff in X. destruct X as [[[A B] C] D].
 exact (conj (width_sound pages _ _ A) (conj (width_sound pages _ _ B)
 (conj (sound pages _ _ _ C) (sound pages _ _ _ D)))).
Qed.
Definition saved st j k:=Z.testbit (word st (id (bank j))) k.
Definition part st j k:=Z.testbit (word st (id (acc j))) k.
Section Read.
Context {d st} (H:observed d st).
Lemma bit_at p i : atwidth p 32 -> 0<=i<32 ->
 ev d st (tap_expr 1 (Tap (id p) 32 (Some i) (page p) (idx p)))=value 1 (Z.b2z (Z.testbit (word st (id p)) i)).
Proof.
 intros A I. assert (P:proper 1 (Tap (id p) 32 (Some i) (page p) (idx p))) by (split;[exact A|cbn;lia]).
 destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
 change (0<=bitSlice (word st (id p)) i (i+1)<2) in R. rewrite <- Reclaim.extract by lia.
 cbn [pick offset key] in T.
 destruct (Z.eq_dec (bitSlice (word st (id p)) i (i+1)) 1) as [B|B].
 - rewrite B in T |- *. exact T.
 - assert (E:bitSlice (word st (id p)) i (i+1)=0) by lia. rewrite E in T |- *. exact T.
Qed.
Lemma step j k : (j<31)%nat -> 0<=k<32 ->
 part st (S j) k=part st j k || (saved st j k && Z.testbit (word st 165934) (Z.of_nat (S j))).
Proof.
 intros J K. destruct (pins _ J) as (A&B&C&D).
 pose proof (bit_at (ReadZero.L 165934 14 707) (Z.of_nat (S j)) ltac:(vm_compute;auto) ltac:(lia)) as V.
 exact (drive d st H _ 32 _ _ ltac:(lia) D (disjunction _ _ _ _ _ _ _
 (from_good d st 32 (op (acc j)) _ (PhysicalPc.get _ _ H _ _ _ _ B))
 (relay d st _ 32 _ _ H ltac:(lia) C (conjunction _ _ _ _ _ _ _
 (from_good d st 32 (op (bank j)) _ (PhysicalPc.get _ _ H _ _ _ _ A)) (fill32 _ _ V)))) k K).
Qed.
Lemma read j k : (j<31)%nat -> StqFastTypeQBBirth.label st=Z.of_nat (S j) -> 0<=k<32 ->
 saved st j k=true -> StqFastTypeQBNow.checkpoint st k=true.
Proof.
 intros J E K B. change (word st 236989=Z.of_nat (S j)) in E.
 assert (F:part st (S j) k=true).
 { rewrite (step _ _ J K),B,(StqFastTypeQCutTag.decode d st H),E,Z.pow2_bits_true by lia. apply orb_true_r. }
 change (part st 31 k=true). assert (R:(S j<=31)%nat) by lia.
 assert (V:forall n,(S j<=n)%nat -> (n<=31)%nat -> part st n k=true).
 { intros n T. induction T;intros L;[exact F|].
 rewrite (step m k ltac:(lia) K),IHT by lia. reflexivity. } exact (V 31%nat R (le_n _)).
Qed.
End Read.
End StqFastTypeQBCpRead.
