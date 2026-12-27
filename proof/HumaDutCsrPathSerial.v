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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutGprOpSelect HumaDutCsrPathMux HumaDutRobDoneOrder HumaDutRobDoneStall HumaDutRobDoneTally HumaDutRobDoneGrant.
Module CsrPathSerial.
Import WbRobMask GprPermitFast RobTally GprOpSelect.
Record row := Row { eq7:link; a:link; u:link; b:link; v:link; c:link; w:link; d0:link; csr:link;
 before:link; blocked:link; pass:link; space:link; valid:link; room:link; fire:link }.
Definition rows:=[
Row (L 219889 2 409) (L 219890 2 410) (L 219891 17 338) (L 219892 2 411) (L 219894 67 441) (L 219895 2 412) (L 219896 102 779) (L 219858 2 399) (L 223698 107 194) (L 223828 94 794) (L 223699 113 125) (L 223704 117 581) (L 223703 431 497) (L 223705 433 661) (L 223674 32 480) (L 223706 436 949);
Row (L 219929 2 624) (L 219930 2 625) (L 219931 18 28) (L 219932 2 626) (L 219933 67 461) (L 219934 2 627) (L 219937 103 17) (L 219899 2 614) (L 223712 107 263) (L 223713 104 699) (L 223714 114 26) (L 223719 117 641) (L 223718 431 498) (L 223720 433 662) (L 223677 67 429) (L 223721 436 950);
Row (L 219971 2 845) (L 219972 2 846) (L 219973 18 136) (L 219974 2 847) (L 219975 67 481) (L 219976 2 848) (L 219977 103 50) (L 219940 2 835) (L 223730 107 294) (L 223732 104 700) (L 223733 114 35) (L 223738 117 651) (L 223737 431 499) (L 223740 433 663) (L 223680 102 748) (L 223741 436 951);
Row (L 220012 2 1072) (L 220013 2 1073) (L 220014 19 37) (L 220015 2 1074) (L 220016 67 501) (L 220017 2 1075) (L 220018 103 80) (L 219981 2 1062) (L 223749 107 322) (L 223751 104 701) (L 223752 114 44) (L 223758 117 661) (L 223757 431 500) (L 223759 433 664) (L 223683 107 152) (L 223760 436 952);
Row (L 220052 2 1305) (L 220053 2 1306) (L 220055 19 145) (L 220056 2 1307) (L 220057 67 521) (L 220058 2 1308) (L 220059 103 107) (L 220022 2 1295) (L 223768 107 347) (L 223771 104 702) (L 223772 114 53) (L 223777 117 671) (L 223776 431 501) (L 223778 433 665) (L 223687 113 108) (L 223779 436 953);
Row (L 220093 3 144) (L 220094 3 145) (L 220095 20 52) (L 220096 3 146) (L 220098 67 541) (L 220099 3 147) (L 220100 103 131) (L 220062 3 134) (L 223788 107 369) (L 223790 104 703) (L 223791 114 62) (L 223796 117 681) (L 223795 431 502) (L 223797 433 666) (L 223690 117 563) (L 223798 436 954);
Row (L 220134 3 389) (L 220135 3 390) (L 220136 20 160) (L 220137 3 391) (L 220138 67 561) (L 220139 3 392) (L 220141 103 152) (L 220103 3 379) (L 223808 107 388) (L 223810 104 704) (L 223811 114 71) (L 223816 117 691) (L 223815 431 503) (L 223817 433 667) (L 223693 120 262) (L 223818 436 955);
Row (L 220175 3 637) (L 220176 3 638) (L 220177 21 65) (L 220178 3 639) (L 220179 67 579) (L 220180 3 640) (L 220181 103 168) (L 220144 3 627) (L 223827 107 398) (L 223830 104 705) (L 223831 114 77) (L 223837 117 697) (L 223836 431 504) (L 223839 433 668) (L 223696 123 588) (L 223840 436 956)].
Definition z:=L 0 0 0.
Definition line i:=nth i rows (Row z z z z z z z z z z z z z z z z).
Definition ps:=[2;3;17;18;19;20;21;32;67;94;102;103;104;107;113;114;117;120;123;431;433;436]%nat.
Definition logical (f:lookup_fn) l e :=
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j 1 false None
    (VExprBinOp VBinBAnd (VExprCast w (VExprUniOp a x)) b)) =>
    (j =? id l) && same w (RV.num 1) && same b (RV.lit 1 1) &&
    (match a with VUniNot=>true | _=>false end) && same x e
  | _=>false end.
Lemma logical_ok ps l e : logical (cache ps) l e=true -> drives l 1 (VExprUniOp VUniNot e).
Proof.
  unfold logical,drives. rewrite cache_ok. destruct (row_at _ _ _) as [[j n c z r]|] eqn:E;[|discriminate].
  destruct n as [|[p|p|]|];try discriminate. destruct c;[discriminate|].
  destruct z;[discriminate|]. destruct r;try discriminate.
  repeat match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate
  end;rewrite !andb_true_iff,Z.eqb_eq;intros [[[[-> A] B] C] D];try discriminate;
  rewrite (same_ok _ _ A),(same_ok _ _ B),(same_ok _ _ D);reflexivity.
Qed.
Definition stage f x y z:=shape_b f y 1 && drives_b f z 1 (VExprBinOp VBinLOr (op x) (op y)).
Definition check f i:=let r:=line i in
 drives_b f (eq7 r) 1 (VExprBinOp VBinEq (op (ty (port i))) (RV.lit 5 7)) &&
 stage f (eq7 r) (a r) (u r) && stage f (u r) (b r) (v r) && stage f (v r) (c r) (w r) &&
 stage f (w r) (d0 r) (csr r) && shape_b f (before r) 1 &&
 drives_b f (blocked r) 1 (la (op (csr r)) (op (before r))) &&
 logical f (pass r) (op (blocked r)) && shape_b f (space r) 1 && drives_b f (valid r) 1 (la (op (space r)) (op (pass r))) &&
 shape_b f (room r) 1 && drives_b f (fire r) 1 (la (op (valid r)) (op (room r))).
Lemma cert:let f:=cache ps in forallb (check f) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires i : (i<8)%nat -> let r:=line i in
 id (fire r)=nth i RobStall.allowed 0.
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma marked x y l : stage (cache ps) x y l=true -> B (id x) true -> B (id l) true.
Proof.
 unfold stage. rewrite andb_true_iff. intros [W D] X.
 exact (CsrIrq.lor _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ D) X
      (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ W))).
Qed.
Lemma idle i : RobEnqueue.active st i -> word st (id (ty (port i)))=7 ->
 flag st (id (before (line i)))=false.
Proof.
 intros [I E] T. apply andb_true_iff in E as [F _].
 pose proof (proj1 (proj1 (RobOrder.permitted _ _ H i I) F)) as Y.
 pose proof (wires _ I) as Eq. rewrite <-Eq in Y.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 unfold check in C. remember (cache ps) as f in C. rewrite !andb_true_iff in C. subst f.
 destruct C as [[[[[[[[[[[Q U] V] W] Z0] B0] G] D] X] J] K] L0].
 pose proof (CsrPathMux.cmp d st H _ _ _ (proj1 (each _ I)) (GprPositiveMask.extract _ _ _ _ Q) ltac:(lia)) as A.
 rewrite T in A.
 pose proof (marked _ _ _ Z0 (marked _ _ _ W (marked _ _ _ V (marked _ _ _ U A)))) as R.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ G) R
    (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ B0))) as S.
 pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ (logical_ok _ _ _ D) S) as M.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ J)
    (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ X)) M) as N.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ L0) N
    (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ K))) as O.
 rewrite (ReadRoute.bit_value _ _ _ _ O),!andb_true_iff,negb_true_iff in Y. exact (proj2 (proj1 Y)).
Qed.
End Circuit.
End CsrPathSerial.
