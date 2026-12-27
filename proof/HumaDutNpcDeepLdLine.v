From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutExLoadAgCheck.
Import Stq StqUpdate StqWrite ExLoadAgCheck ExLoadAgPath ExLoadAgSelect.
Module NpcDeepLdLine.
Record port:=Port {src:source; ok:pin; position:pin}.
Definition lane0:=Port src0 (point 53001 296 106) (point 236400 849 428).
Definition cmp0:=[(point 129630 8 77);(point 130054 8 78);(point 130462 8 79);(point 130876 8 80);(point 131285 8 81);(point 131667 8 82);(point 132104 8 83);(point 132495 8 84);(point 132855 8 85);(point 133252 8 86);(point 133643 8 87);(point 134057 8 88);(point 134493 8 89);(point 134909 8 90);(point 135303 8 91);(point 135698 8 92);(point 136095 8 93);(point 136492 8 94);(point 136929 8 95);(point 137362 8 96);(point 137756 8 97);(point 138140 8 98);(point 138543 8 99);(point 138928 8 100);(point 139364 8 101);(point 139797 8 102);(point 140205 8 103);(point 140585 8 104);(point 140982 8 105);(point 141368 8 106);(point 141806 8 107);(point 142242 8 108);(point 142639 8 109);(point 143027 8 110);(point 143426 8 111);(point 143809 8 112);(point 144240 8 113);(point 144677 8 114);(point 145084 8 115);(point 145472 8 116);(point 145868 8 117);(point 146257 8 118);(point 146676 8 119);(point 147113 8 120);(point 147523 8 121);(point 147917 8 122);(point 148315 8 123);(point 148708 8 124);(point 149111 8 125);(point 149547 8 126);(point 149976 8 127);(point 150368 8 128);(point 150757 8 129);(point 151158 8 130);(point 151547 8 131);(point 151981 8 132);(point 152420 8 133);(point 152823 8 134);(point 153218 8 135);(point 153611 8 136);(point 154014 8 137);(point 154418 8 138);(point 154829 8 139);(point 155240 8 140)].
Definition lane1:=Port src1 (point 52981 296 105) (point 236371 849 399).
Definition cmp1:=[(point 129623 7 1231);(point 130047 7 1232);(point 130456 7 1233);(point 130870 7 1234);(point 131279 7 1235);(point 131661 7 1236);(point 132097 7 1237);(point 132489 7 1238);(point 132849 7 1239);(point 133246 7 1240);(point 133637 7 1241);(point 134050 7 1242);(point 134487 7 1243);(point 134903 7 1244);(point 135297 7 1245);(point 135692 7 1246);(point 136089 7 1247);(point 136485 7 1248);(point 136922 7 1249);(point 137356 7 1250);(point 137750 7 1251);(point 138134 7 1252);(point 138537 7 1253);(point 138921 7 1254);(point 139357 7 1255);(point 139791 7 1256);(point 140198 7 1257);(point 140578 7 1258);(point 140976 7 1259);(point 141362 7 1260);(point 141799 7 1261);(point 142235 7 1262);(point 142633 7 1263);(point 143021 7 1264);(point 143419 7 1265);(point 143803 7 1266);(point 144233 7 1267);(point 144670 7 1268);(point 145077 7 1269);(point 145466 7 1270);(point 145862 7 1271);(point 146251 7 1272);(point 146670 7 1273);(point 147106 7 1274);(point 147517 7 1275);(point 147911 7 1276);(point 148308 7 1277);(point 148702 7 1278);(point 149104 7 1279);(point 149541 7 1280);(point 149970 7 1281);(point 150362 7 1282);(point 150751 7 1283);(point 151151 7 1284);(point 151540 7 1285);(point 151975 7 1286);(point 152413 7 1287);(point 152817 7 1288);(point 153212 7 1289);(point 153605 7 1290);(point 154007 7 1291);(point 154412 7 1292);(point 154823 7 1293);(point 155234 7 1294)].
Definition lane2:=Port src2 (point 52961 296 104) (point 236342 849 370).
Definition cmp2:=[(point 129616 7 1037);(point 130041 7 1038);(point 130449 7 1039);(point 130864 7 1040);(point 131273 7 1041);(point 131654 7 1042);(point 132090 7 1043);(point 132483 7 1044);(point 132843 7 1045);(point 133240 7 1046);(point 133631 7 1047);(point 134044 7 1048);(point 134480 7 1049);(point 134897 7 1050);(point 135291 7 1051);(point 135686 7 1052);(point 136082 7 1053);(point 136478 7 1054);(point 136916 7 1055);(point 137350 7 1056);(point 137744 7 1057);(point 138128 7 1058);(point 138531 7 1059);(point 138915 7 1060);(point 139351 7 1061);(point 139784 7 1062);(point 140191 7 1063);(point 140571 7 1064);(point 140970 7 1065);(point 141356 7 1066);(point 141792 7 1067);(point 142229 7 1068);(point 142626 7 1069);(point 143014 7 1070);(point 143413 7 1071);(point 143795 7 1072);(point 144226 7 1073);(point 144663 7 1074);(point 145071 7 1075);(point 145459 7 1076);(point 145856 7 1077);(point 146245 7 1078);(point 146663 7 1079);(point 147099 7 1080);(point 147511 7 1081);(point 147905 7 1082);(point 148301 7 1083);(point 148696 7 1084);(point 149098 7 1085);(point 149534 7 1086);(point 149964 7 1087);(point 150356 7 1088);(point 150744 7 1089);(point 151145 7 1090);(point 151534 7 1091);(point 151968 7 1092);(point 152406 7 1093);(point 152811 7 1094);(point 153206 7 1095);(point 153599 7 1096);(point 154000 7 1097);(point 154406 7 1098);(point 154817 7 1099);(point 155228 7 1100)].
Definition lane3:=Port src3 (point 52940 296 103) (point 236313 849 341).
Definition cmp3:=[(point 129610 7 843);(point 130034 7 844);(point 130442 7 845);(point 130858 7 846);(point 131266 7 847);(point 131647 7 848);(point 132083 7 849);(point 132477 7 850);(point 132836 7 851);(point 133234 7 852);(point 133625 7 853);(point 134037 7 854);(point 134473 7 855);(point 134891 7 856);(point 135285 7 857);(point 135679 7 858);(point 136076 7 859);(point 136472 7 860);(point 136909 7 861);(point 137343 7 862);(point 137738 7 863);(point 138121 7 864);(point 138524 7 865);(point 138909 7 866);(point 139344 7 867);(point 139778 7 868);(point 140184 7 869);(point 140565 7 870);(point 140963 7 871);(point 141349 7 872);(point 141786 7 873);(point 142222 7 874);(point 142619 7 875);(point 143008 7 876);(point 143407 7 877);(point 143789 7 878);(point 144219 7 879);(point 144657 7 880);(point 145064 7 881);(point 145453 7 882);(point 145850 7 883);(point 146239 7 884);(point 146656 7 885);(point 147093 7 886);(point 147505 7 887);(point 147899 7 888);(point 148295 7 889);(point 148690 7 890);(point 149091 7 891);(point 149527 7 892);(point 149958 7 893);(point 150350 7 894);(point 150738 7 895);(point 151139 7 896);(point 151527 7 897);(point 151961 7 898);(point 152399 7 899);(point 152805 7 900);(point 153199 7 901);(point 153591 7 902);(point 153994 7 903);(point 154399 7 904);(point 154810 7 905);(point 155222 7 906)].

Definition ports:=[lane0;lane1;lane2;lane3].
Definition expr q r:=let x:=ref (position r) in
 if q=?0 then VExprUniOp VUniNot x else VExprBinOp VBinEq x (RV.lit 6 q).
Definition eq_b f (p:pin) w a:=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k v false None y) => (k =? id p) && (v =? w) && ResultCheck.same y (RV.resize w a)
 | _ => false end.

Definition check f q r l c:=widthb f (ok r) 1 && widthb f (position r) 6 &&
 eq_b f c 1 (expr q r) && eq_b f (active l) 1 (VExprBinOp VBinLAnd (ref (ok r)) (ref c)).
Definition test f n:=let q:=Z.of_nat n in let u:=ExLoadAgPath.route q in
 check f q lane0 (s0 u) (nth n cmp0 (point 0 0 0)) &&
 check f q lane1 (s1 u) (nth n cmp1 (point 0 0 0)) &&
 check f q lane2 (s2 u) (nth n cmp2 (point 0 0 0)) &&
 check f q lane3 (s3 u) (nth n cmp3 (point 0 0 0)).
Lemma checked:forallb (test cache) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decode p e:eq_b cache p 1 e=true -> drives p 1 e.
Proof.
 unfold eq_b. rewrite cached. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Section Entry.
Variables d st:State.
Hypothesis H:observed d st.
Definition fires r q:= flag_of st (ok r)=true /\ word st (id (position r))=q.
Lemma equal q r l c:0<=q<64 -> check cache q r l c=true ->
 flag_of st (active l)=true -> fires r q.
Proof.
 intros Q A G. unfold check in A. rewrite !andb_true_iff in A. destruct A as [[[E M] B] V].
 apply member_ok in E,M. unfold member in E,M. rewrite cached in E,M.
 pose proof (decode _ _ V) as X. pose proof (decode _ _ B) as Y.
 pose proof (StqWrite.full _ _ H _ 6 ltac:(lia) M) as F.
 assert (C:PhysicalGuard.read d st (id c) (word st (id (position r))=?q)).
 { unfold expr in Y. cbv zeta in Y. destruct (q=?0) eqn:J.
   - apply Z.eqb_eq in J. subst q. apply (compute _ _ H _ _ _ _ _ _ Y).
     destruct F as [T U]. unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in U. rewrite U.
     set (x:=word st (id (position r))) in *. replace x with (Z.of_nat (Z.to_nat x)) by lia.
     assert (I:(Z.to_nat x<64)%nat) by lia. revert I. generalize (Z.to_nat x). intros n N.
     do 64 (destruct n;[reflexivity|]);lia.
   - exact (ExLoadAgSelect.equal _ _ H _ 6 _ _ _ _ Y F (conj Q eq_refl)). }
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ X (StqWrite.flagbit _ _ H _ E) C) as D.
 unfold flag_of in G. rewrite (ReadRoute.bit_value _ _ _ _ D) in G.  rewrite andb_true_iff,Z.eqb_eq in G. exact G.
Qed.
End Entry.
End NpcDeepLdLine.
