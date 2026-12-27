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
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.
Module NpcDeepLdState.
Import ReadZero NpcBankCheck.
Record row:=Row { slot:link; masked:link; drive_in:link }.
Definition pages:=[838;839;840;855;856]%nat.
Definition rows:=[Row (L 245642 855 791) (L 358433 839 231) (L 129966 838 455);
Row (L 245917 855 1066) (L 357995 839 230) (L 130378 838 453);
Row (L 246192 855 1341) (L 357581 839 229) (L 130793 838 451);
Row (L 246467 855 1616) (L 357150 839 228) (L 131206 838 449);
Row (L 246742 856 232) (L 356736 839 227) (L 131597 838 447);
Row (L 247017 856 507) (L 356280 839 226) (L 132016 838 445);
Row (L 247142 856 632) (L 355833 839 225) (L 132416 838 443);
Row (L 247167 856 657) (L 355388 839 224) (L 132781 838 441);
Row (L 247192 856 682) (L 354928 839 223) (L 133172 838 439);
Row (L 247217 856 707) (L 354479 839 222) (L 133571 838 437);
Row (L 245667 855 816) (L 354050 839 220) (L 133964 838 433);
Row (L 245692 855 841) (L 353626 839 219) (L 134401 838 431);
Row (L 245717 855 866) (L 353219 839 218) (L 134834 838 429);
Row (L 245742 855 891) (L 352781 839 217) (L 135235 838 427);
Row (L 245767 855 916) (L 352374 839 216) (L 135616 838 425);
Row (L 245792 855 941) (L 351923 839 215) (L 136018 838 423);
Row (L 245817 855 966) (L 351468 839 214) (L 136402 838 421);
Row (L 245842 855 991) (L 351025 839 213) (L 136840 838 419);
Row (L 245867 855 1016) (L 350567 839 212) (L 137275 838 417);
Row (L 245892 855 1041) (L 350115 839 211) (L 137678 838 415);
Row (L 245942 855 1091) (L 349665 839 209) (L 138058 838 411);
Row (L 245967 855 1116) (L 349236 839 208) (L 138458 838 409);
Row (L 245992 855 1141) (L 348819 839 207) (L 138844 838 407);
Row (L 246017 855 1166) (L 348403 839 206) (L 139278 838 405);
Row (L 246042 855 1191) (L 348009 839 205) (L 139713 838 403);
Row (L 246067 855 1216) (L 347560 839 204) (L 140113 838 401);
Row (L 246092 855 1241) (L 347105 839 203) (L 140503 838 399);
Row (L 246117 855 1266) (L 346664 839 202) (L 140900 838 397);
Row (L 246142 855 1291) (L 346199 839 201) (L 141284 838 395);
Row (L 246167 855 1316) (L 345752 839 200) (L 141712 838 393);
Row (L 246217 855 1366) (L 345298 839 198) (L 142149 838 389);
Row (L 246242 855 1391) (L 344862 839 197) (L 142555 838 387);
Row (L 246267 855 1416) (L 344446 839 196) (L 142946 838 385);
Row (L 246292 855 1441) (L 344019 839 195) (L 143347 838 383);
Row (L 246317 855 1466) (L 343614 839 194) (L 143737 838 381);
Row (L 246342 855 1491) (L 343170 839 193) (L 144146 838 379);
Row (L 246367 855 1516) (L 342738 839 192) (L 144584 838 377);
Row (L 246392 855 1541) (L 342309 839 191) (L 145003 838 375);
Row (L 246417 855 1566) (L 341856 839 190) (L 145397 838 373);
Row (L 246442 855 1591) (L 341413 839 189) (L 145788 838 371);
Row (L 246492 855 1641) (L 340661 839 187) (L 146186 838 367);
Row (L 246517 856 7) (L 335291 839 186) (L 146583 838 365);
Row (L 246542 856 32) (L 330832 839 185) (L 147020 838 363);
Row (L 246567 856 57) (L 325176 839 182) (L 147453 838 357);
Row (L 246592 856 82) (L 319599 839 180) (L 147848 838 353);
Row (L 246617 856 107) (L 313928 839 179) (L 148233 838 351);
Row (L 246642 856 132) (L 308246 839 178) (L 148636 838 349);
Row (L 246667 856 157) (L 302750 839 177) (L 149019 838 347);
Row (L 246692 856 182) (L 297345 839 176) (L 149455 838 345);
Row (L 246717 856 207) (L 292014 839 175) (L 149890 838 343);
Row (L 246767 856 257) (L 286567 839 173) (L 150295 838 339);
Row (L 246792 856 282) (L 281745 839 172) (L 150675 838 337);
Row (L 246817 856 307) (L 278952 839 171) (L 151075 838 335);
Row (L 246842 856 332) (L 273673 839 170) (L 151460 838 333);
Row (L 246867 856 357) (L 359410 839 169) (L 151895 838 331);
Row (L 246892 856 382) (L 355101 840 1) (L 152331 839 2);
Row (L 246917 856 407) (L 350669 839 221) (L 152735 838 435);
Row (L 246942 856 432) (L 346256 839 210) (L 153132 838 413);
Row (L 246967 856 457) (L 341829 839 199) (L 153534 838 391);
Row (L 246992 856 482) (L 297882 839 188) (L 153929 838 369);
Row (L 247042 856 532) (L 342264 839 174) (L 154335 838 341);
Row (L 247067 856 557) (L 334973 839 181) (L 154740 838 355);
Row (L 247092 856 582) (L 334521 839 184) (L 155143 838 361);
Row (L 247117 856 607) (L 333608 839 183) (L 155599 838 359)].

Definition route q:=nth (Z.to_nat q) rows (Row (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition mask := map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 857).
Definition latch_b (f:ResultCheck.lookup_fn) l w e :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn j u true None x) => (j =? id l) && (u =? w) && ResultCheck.same x (RV.resize w e)
 | _ => false end.
Lemma latch_ok m l w x : latch_b (ResultCheck.cache m) l w (op x)=true -> saves l w x.
Proof.
 unfold latch_b,saves,op. rewrite ResultCheck.cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.

Definition check f q :=
 let r:=route (Z.of_nat q) in
 (id (slot r)=?LdOwnerRead.ff (Z.of_nat q) 24) &&
 latch_b f (slot r) 4 (op (masked r)) && widthb f (drive_in r) 4 &&
 drive f (masked r) 4 (keep 4 (op (drive_in r))).
Lemma checked : forallb (check (ResultCheck.cache mask)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Definition busy st q := negb (word st (LdOwnerRead.ff q 24)=?0).
Theorem step init env s k q :
 DutTrace.legal init env s (S k) -> 0<=q<64 ->
 let st:=fst(s k) in let after:=fst(s(S k)) in
 busy after q=true -> DutTrace.signal (env k) reset_n_id 1 1 /\
 word after (LdOwnerRead.ff q 24)=word st (id (drive_in (route q))).
Proof.
 intros L B st after A.
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold check in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 rewrite !andb_true_iff,Z.eqb_eq in W. destruct W as [[[X P] T] M].
 apply latch_ok in P. apply width_ok in T. apply drive_ok in M.
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (DutInput.at_edge _ _ _ _ K) as [g [G [J _]]].
 destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
 destruct (PhysicalPc.get _ _ G _ _ _ _ T) as [C D].
 pose proof (masked_value _ _ G _ 4 _ b _ M ltac:(lia) C
    (eq_trans (J _ _ _ Retire.reset_row) (proj2 R)) D) as Y.
 unfold busy,after,word in A. rewrite <-X,(EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)) in A.
 rewrite (proj1 (typed _ _ G _ _ _ _ (width_of _ _ _ M))) in Y.
 rewrite Y in A. destruct b;[|discriminate]. split;[exact R|].
 unfold after,st,word at 1. rewrite <-X,(EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)),Y. reflexivity.
Qed.
End NpcDeepLdState.
