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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
Module LdOwnerEnable.
Definition comparisons := [
 [(P 129653 743 117);(P 129650 743 52);(P 129648 742 335);(P 129646 742 270);(P 129643 742 205);(P 129641 742 140);(P 129639 742 75);(P 129636 742 10)];
 [(P 130075 743 118);(P 130073 743 53);(P 130070 742 336);(P 130068 742 271);(P 130066 742 206);(P 130064 742 141);(P 130062 742 76);(P 130060 742 11)];
 [(P 130485 743 119);(P 130483 743 54);(P 130481 742 337);(P 130478 742 272);(P 130476 742 207);(P 130474 742 142);(P 130471 742 77);(P 130469 742 12)];
 [(P 130899 743 120);(P 130897 743 55);(P 130895 742 338);(P 130893 742 273);(P 130890 742 208);(P 130888 742 143);(P 130886 742 78);(P 130882 742 13)];
 [(P 131305 743 121);(P 131303 743 56);(P 131301 742 339);(P 131299 742 274);(P 131297 742 209);(P 131295 742 144);(P 131293 742 79);(P 131291 742 14)];
 [(P 131690 743 122);(P 131688 743 57);(P 131685 742 340);(P 131683 742 275);(P 131681 742 210);(P 131679 742 145);(P 131676 742 80);(P 131674 742 15)];
 [(P 132125 743 123);(P 132123 743 58);(P 132121 742 341);(P 132118 742 276);(P 132116 742 211);(P 132114 742 146);(P 132112 742 81);(P 132110 742 16)];
 [(P 132515 743 124);(P 132513 743 59);(P 132511 742 342);(P 132509 742 277);(P 132507 742 212);(P 132505 742 147);(P 132503 742 82);(P 132501 742 17)];
 [(P 132877 743 125);(P 132875 743 60);(P 132872 742 343);(P 132870 742 278);(P 132868 742 213);(P 132866 742 148);(P 132864 742 83);(P 132862 742 18)];
 [(P 133273 743 126);(P 133271 743 61);(P 133269 742 344);(P 133267 742 279);(P 133265 742 214);(P 133263 742 149);(P 133261 742 84);(P 133259 742 19)];
 [(P 133663 743 127);(P 133661 743 62);(P 133659 742 345);(P 133657 742 280);(P 133655 742 215);(P 133653 742 150);(P 133651 742 85);(P 133649 742 20)];
 [(P 134080 743 128);(P 134078 743 63);(P 134075 742 346);(P 134073 742 281);(P 134071 742 216);(P 134068 742 151);(P 134066 742 86);(P 134064 742 21)];
 [(P 134516 743 129);(P 134514 743 64);(P 134512 742 347);(P 134509 742 282);(P 134507 742 217);(P 134505 742 152);(P 134502 742 87);(P 134500 742 22)];
 [(P 134929 743 130);(P 134927 743 65);(P 134925 743 0);(P 134923 742 283);(P 134921 742 218);(P 134919 742 153);(P 134917 742 88);(P 134915 742 23)];
 [(P 135324 743 131);(P 135322 743 66);(P 135320 743 1);(P 135318 742 284);(P 135316 742 219);(P 135313 742 154);(P 135311 742 89);(P 135309 742 24)];
 [(P 135720 743 132);(P 135718 743 67);(P 135715 743 2);(P 135713 742 285);(P 135711 742 220);(P 135709 742 155);(P 135707 742 90);(P 135705 742 25)];
 [(P 136116 743 133);(P 136114 743 68);(P 136112 743 3);(P 136110 742 286);(P 136108 742 221);(P 136106 742 156);(P 136104 742 91);(P 136101 742 26)];
 [(P 136516 743 134);(P 136512 743 69);(P 136510 743 4);(P 136508 742 287);(P 136505 742 222);(P 136503 742 157);(P 136501 742 92);(P 136499 742 27)];
 [(P 136952 743 135);(P 136950 743 70);(P 136947 743 5);(P 136945 742 288);(P 136943 742 223);(P 136940 742 158);(P 136938 742 93);(P 136936 742 28)];
 [(P 137382 743 136);(P 137380 743 71);(P 137378 743 6);(P 137376 742 289);(P 137374 742 224);(P 137372 742 159);(P 137370 742 94);(P 137368 742 29)];
 [(P 137776 743 137);(P 137774 743 72);(P 137772 743 7);(P 137770 742 290);(P 137768 742 225);(P 137766 742 160);(P 137764 742 95);(P 137762 742 30)];
 [(P 138162 743 138);(P 138160 743 73);(P 138157 743 8);(P 138155 742 291);(P 138153 742 226);(P 138151 742 161);(P 138149 742 96);(P 138147 742 31)];
 [(P 138563 743 139);(P 138561 743 74);(P 138559 743 9);(P 138557 742 292);(P 138555 742 227);(P 138553 742 162);(P 138551 742 97);(P 138549 742 32)];
 [(P 138950 743 140);(P 138948 743 75);(P 138946 743 10);(P 138944 742 293);(P 138941 742 228);(P 138939 742 163);(P 138937 742 98);(P 138934 742 33)];
 [(P 139387 743 141);(P 139384 743 76);(P 139382 743 11);(P 139380 742 294);(P 139378 742 229);(P 139375 742 164);(P 139373 742 99);(P 139371 742 34)];
 [(P 139821 743 142);(P 139819 743 77);(P 139815 743 12);(P 139813 742 295);(P 139811 742 230);(P 139809 742 165);(P 139806 742 100);(P 139804 742 35)];
 [(P 140227 743 143);(P 140225 743 78);(P 140223 743 13);(P 140220 742 296);(P 140218 742 231);(P 140216 742 166);(P 140214 742 101);(P 140211 742 36)];
 [(P 140607 743 144);(P 140604 743 79);(P 140602 743 14);(P 140600 742 297);(P 140598 742 232);(P 140596 742 167);(P 140594 742 102);(P 140592 742 37)];
 [(P 141005 743 145);(P 141003 743 80);(P 141000 743 15);(P 140998 742 298);(P 140996 742 233);(P 140993 742 168);(P 140991 742 103);(P 140989 742 38)];
 [(P 141391 743 146);(P 141389 743 81);(P 141387 743 16);(P 141384 742 299);(P 141382 742 234);(P 141380 742 169);(P 141377 742 104);(P 141375 742 39)];
 [(P 141829 743 147);(P 141826 743 82);(P 141824 743 17);(P 141822 742 300);(P 141819 742 235);(P 141817 742 170);(P 141815 742 105);(P 141812 742 40)];
 [(P 142265 743 148);(P 142263 743 83);(P 142260 743 18);(P 142258 742 301);(P 142256 742 236);(P 142253 742 171);(P 142251 742 106);(P 142249 742 41)];
 [(P 142662 743 149);(P 142660 743 84);(P 142658 743 19);(P 142655 742 302);(P 142653 742 237);(P 142651 742 172);(P 142648 742 107);(P 142646 742 42)];
 [(P 143048 743 150);(P 143046 743 85);(P 143044 743 20);(P 143042 742 303);(P 143040 742 238);(P 143038 742 173);(P 143036 742 108);(P 143033 742 43)];
 [(P 143448 743 151);(P 143445 743 86);(P 143443 743 21);(P 143441 742 304);(P 143439 742 239);(P 143436 742 174);(P 143434 742 109);(P 143432 742 44)];
 [(P 143831 743 152);(P 143829 743 87);(P 143826 743 22);(P 143824 742 305);(P 143822 742 240);(P 143820 742 175);(P 143818 742 110);(P 143816 742 45)];
 [(P 144262 743 153);(P 144260 743 88);(P 144258 743 23);(P 144255 742 306);(P 144253 742 241);(P 144251 742 176);(P 144249 742 111);(P 144246 742 46)];
 [(P 144700 743 154);(P 144697 743 89);(P 144695 743 24);(P 144693 742 307);(P 144690 742 242);(P 144688 742 177);(P 144686 742 112);(P 144684 742 47)];
 [(P 145106 743 155);(P 145104 743 90);(P 145102 743 25);(P 145100 742 308);(P 145098 742 243);(P 145096 742 178);(P 145094 742 113);(P 145092 742 48)];
 [(P 145493 743 156);(P 145491 743 91);(P 145489 743 26);(P 145487 742 309);(P 145485 742 244);(P 145483 742 179);(P 145480 742 114);(P 145478 742 49)];
 [(P 145890 743 157);(P 145887 743 92);(P 145885 743 27);(P 145883 742 310);(P 145881 742 245);(P 145879 742 180);(P 145877 742 115);(P 145874 742 50)];
 [(P 146277 743 158);(P 146275 743 93);(P 146273 743 28);(P 146271 742 311);(P 146269 742 246);(P 146267 742 181);(P 146265 742 116);(P 146263 742 51)];
 [(P 146699 743 159);(P 146697 743 94);(P 146695 743 29);(P 146692 742 312);(P 146690 742 247);(P 146688 742 182);(P 146685 742 117);(P 146683 742 52)];
 [(P 147135 743 160);(P 147133 743 95);(P 147131 743 30);(P 147129 742 313);(P 147126 742 248);(P 147124 742 183);(P 147122 742 118);(P 147119 742 53)];
 [(P 147543 743 161);(P 147541 743 96);(P 147539 743 31);(P 147537 742 314);(P 147535 742 249);(P 147533 742 184);(P 147531 742 119);(P 147529 742 54)];
 [(P 147937 743 162);(P 147935 743 97);(P 147933 743 32);(P 147931 742 315);(P 147929 742 250);(P 147927 742 185);(P 147925 742 120);(P 147923 742 55)];
 [(P 148336 743 163);(P 148334 743 98);(P 148332 743 33);(P 148330 742 316);(P 148328 742 251);(P 148326 742 186);(P 148324 742 121);(P 148321 742 56)];
 [(P 148728 743 164);(P 148726 743 99);(P 148724 743 34);(P 148722 742 317);(P 148720 742 252);(P 148718 742 187);(P 148716 742 122);(P 148714 742 57)];
 [(P 149134 743 165);(P 149132 743 100);(P 149129 743 35);(P 149127 742 318);(P 149125 742 253);(P 149122 742 188);(P 149120 742 123);(P 149118 742 58)];
 [(P 149571 743 166);(P 149569 743 101);(P 149567 743 36);(P 149564 742 319);(P 149562 742 254);(P 149560 742 189);(P 149556 742 124);(P 149554 742 59)];
 [(P 149996 743 167);(P 149994 743 102);(P 149992 743 37);(P 149990 742 320);(P 149988 742 255);(P 149986 742 190);(P 149984 742 125);(P 149982 742 60)];
 [(P 150388 743 168);(P 150386 743 103);(P 150384 743 38);(P 150382 742 321);(P 150380 742 256);(P 150378 742 191);(P 150376 742 126);(P 150374 742 61)];
 [(P 150778 743 169);(P 150776 743 104);(P 150774 743 39);(P 150772 742 322);(P 150770 742 257);(P 150768 742 192);(P 150765 742 127);(P 150763 742 62)];
 [(P 151178 743 170);(P 151176 743 105);(P 151174 743 40);(P 151172 742 323);(P 151170 742 258);(P 151168 742 193);(P 151166 742 128);(P 151164 742 63)];
 [(P 151570 743 171);(P 151567 743 106);(P 151565 743 41);(P 151563 742 324);(P 151561 742 259);(P 151558 742 194);(P 151556 742 129);(P 151554 742 64)];
 [(P 152004 743 172);(P 152002 743 107);(P 151999 743 42);(P 151997 742 325);(P 151995 742 260);(P 151993 742 195);(P 151990 742 130);(P 151988 742 65)];
 [(P 152442 743 173);(P 152440 743 108);(P 152438 743 43);(P 152435 742 326);(P 152433 742 261);(P 152431 742 196);(P 152429 742 131);(P 152426 742 66)];
 [(P 152844 743 174);(P 152842 743 109);(P 152840 743 44);(P 152838 742 327);(P 152836 742 262);(P 152834 742 197);(P 152832 742 132);(P 152830 742 67)];
 [(P 153238 743 175);(P 153236 743 110);(P 153234 743 45);(P 153232 742 328);(P 153230 742 263);(P 153228 742 198);(P 153226 742 133);(P 153224 742 68)];
 [(P 153633 743 176);(P 153631 743 111);(P 153629 743 46);(P 153626 742 329);(P 153624 742 264);(P 153622 742 199);(P 153620 742 134);(P 153618 742 69)];
 [(P 154037 743 177);(P 154034 743 112);(P 154032 743 47);(P 154030 742 330);(P 154026 742 265);(P 154024 742 200);(P 154022 742 135);(P 154020 742 70)];
 [(P 154440 743 178);(P 154438 743 113);(P 154435 743 48);(P 154433 742 331);(P 154431 742 266);(P 154429 742 201);(P 154427 742 136);(P 154425 742 71)];
 [(P 154849 743 179);(P 154847 743 114);(P 154845 743 49);(P 154843 742 332);(P 154841 742 267);(P 154839 742 202);(P 154837 742 137);(P 154835 742 72)];
 [(P 155261 743 180);(P 155259 743 115);(P 155257 743 50);(P 155255 742 333);(P 155252 742 268);(P 155250 742 203);(P 155248 742 138);(P 155246 742 73)]].
Definition check f p c :=
 let b := fst p in let r := snd p in
 seen f c (id c) 1 &&
 SqNextWaveCert.eqn f (gate b) 1 (VExprBinOp VBinLAnd (ref (en r)) (ref c)).
Fixpoint all_gates f ps cs := match ps,cs with
 | [],_ => true
 | p::tl,c::ct => check f p c && all_gates f tl ct
 | _,_ => false end.
Definition cache :=
 let a := StqPack.bank 742 in let b := StqPack.bank 743 in let c := StqPack.bank 744 in
 fun p n => nth_error (if Z.of_nat p =? 742 then a else if Z.of_nat p =? 743 then b
   else if Z.of_nat p =? 744 then c else StqPack.bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
 unfold cache. enough (forall p, nth_error (StqPack.bank p) n = row_at cells p n) as T.
 { repeat match goal with
   | |- context[if Z.of_nat p =? ?k then _ else _] =>
     destruct (Z.of_nat p =? k) eqn:?;[replace p with (Z.to_nat k) by
        (match goal with E:(Z.of_nat p =? k)=true |- _ => apply Z.eqb_eq in E;rewrite <- E,Nat2Z.id;reflexivity end);apply T|]
   end. apply T. }
 clear p. intro p. unfold StqPack.bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
   try reflexivity;destruct n;reflexivity.
Qed.
Lemma verified : (let f:=cache in forallb (fun n => all_gates f (path (Z.of_nat n)) (nth n comparisons [])) (seq 0 64)) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma decoded d st p r c : observed d st -> check cache (p,r) c = true ->
 valid r -> flag_of st (gate p) = true -> flag_of st (en r) = true.
Proof.
 intros H V [E _] A. unfold check in V. cbn [fst snd] in V.
 apply andb_true_iff in V as [M G].
 assert (K:member (row_at cells) c 1).
 { unfold member. unfold seen in M. rewrite cached in M.
   destruct (row_at cells _ _) as [[j u b a x]|];[|discriminate]. destruct a;[discriminate|].
   rewrite !andb_true_iff,!Z.eqb_eq in M. tauto. }
 assert (T:drives (gate p) 1 (VExprBinOp VBinLAnd (ref (en r)) (ref c))).
 { unfold SqNextWaveCert.eqn in G. rewrite cached in G. unfold drives.
   destruct (row_at cells _ _) as [[j u b a x]|];[|discriminate]. destruct b,a;try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in G. destruct G as [[-> ->] R]. rewrite (sound _ _ R). reflexivity. }
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ T (StqWrite.flagbit _ _ H _ E) (StqWrite.flagbit _ _ H _ K)) as X.
 unfold flag_of,flag in A. rewrite (Stq.result _ _ H _ _ _ _ T X) in A.
 destruct (flag_of st (en r));[reflexivity|discriminate].
Qed.
Lemma enabled d st q r : observed d st -> 0<=q<64 -> winner st q = Some r ->
 flag_of st (en r) = true.
Proof.
 intros H B. pose proof verified as V. cbv zeta in V. rewrite forallb_forall in V.
 specialize (V (Z.to_nat q) ltac:(apply in_seq;lia)). rewrite Z2Nat.id in V by lia.
 pose proof (LdOwnerPaths.verified _ B) as T. unfold verify in T. cbv zeta in T.
 rewrite !andb_true_iff,Nat.eqb_eq in T.
 assert (W:Forall valid (map snd (path q))) by (rewrite inputs_checked by tauto;exact sources).
 unfold winner. revert V W. generalize (path q),(nth (Z.to_nat q) comparisons []).
 induction l as [|[g s] tl IH];intros [|c ct] U R D;try discriminate.
 cbn [all_gates] in U. apply andb_true_iff in U as [X Y]. inversion R as [|? ? K M];subst.
 cbn [chosen] in D. destruct (flag_of st (gate g)) eqn:F;[|exact (IH _ Y M D)].
 inversion D;subst. exact (decoded _ _ _ _ _ H X K F).
Qed.
End LdOwnerEnable.
