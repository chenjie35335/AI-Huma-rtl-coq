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
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract HumaDutMatchTree HumaDutArbCheck HumaDutGprLastImmPins HumaDutWbRobMask.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutStqFastTypeAlu
 HumaDutSeqFetch HumaDutGprOpPins HumaDutGprPositiveOp HumaDutTrapLogic HumaDutGprPositivePins.
From Huma Require Import HumaDutCsrPathVector.
From Huma Require Import HumaDutReadTree HumaDutGprLastImmPins HumaDutCsrNormalImmediate HumaDutMatchExtract.
From Huma Require Import HumaDutCsrPathClass HumaDutCsrPathId.
From Huma Require Import HumaDutCsrPathClassRaw HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPermitTree.
From Huma Require Import HumaDutCsrPathMark HumaDutPipelineSeipVector.
From Huma Require Import HumaDutGprLastImmRaw HumaDutMatchExtract.
Module PipelineSeipKnownBus.
Import ReadZero StqFastTypeTree MatchTree MatchExtract CsrPathMark.
Definition addresses := [773;833;834;772;836;835;832;768;771;770;321;261;322;320;323;256;260;324;384;3860;769].
Definition wires := [[132841;132859;132874;132885;132895;132905;132908;132918;132931;132935;132946;132958;132972;132984;132998;133016;133037;133050;133052;133067;133085];
 [135376;135379;135392;135402;135415;135429;135443;135461;135481;135492;135496;135511;135529;135544;135554;135556;135565;135566;135577;135579;135585];
 [137926;137935;137940;137956;137973;137988;137996;137998;138007;138009;138019;138020;138028;138030;138043;138054;138060;138067;138070;138071;138072];
 [140453;140455;140465;140467;140474;140475;140490;140499;140506;140511;140514;140515;140516;140520;140528;140538;140547;140552;140563;140572;140591];
 [142951;142954;142957;142959;142960;142966;142972;142981;142990;142996;143006;143017;143035;143049;143061;143068;143078;143082;143095;143105;143110];
 [145436;145443;145451;145464;145481;145495;145508;145513;145524;145528;145540;145549;145555;145569;145578;145589;145606;145620;145639;145659;145665];
 [147967;147972;147985;147992;147999;148015;148023;148034;148050;148066;148085;148103;148109;148117;148135;148149;148165;148170;148177;148182;148187];
 [150492;150510;150530;150548;150552;150562;150578;150595;150611;150614;150623;150625;150632;150637;150641;150646;150648;150666;150671;150681;150685]].
Definition probe (i n:nat):=L (nth n (nth i wires []) 0) 394 (17+i*62+n)%nat.
Definition leaf i n:=Field 1 (StqFastTypeTree.full (probe i n)).
Definition terms i:=(Cat (Cat (leaf i 20%nat) (Cat (Cat (leaf i 19%nat) (leaf i 18%nat)) (Cat (leaf i 17%nat) (leaf i 16%nat)))) (Cat (Cat (Cat (Cat (leaf i 15%nat) (leaf i 14%nat)) (Cat (leaf i 13%nat) (leaf i 12%nat))) (Cat (Cat (leaf i 11%nat) (leaf i 10%nat)) (Cat (leaf i 9%nat) (leaf i 8%nat)))) (Cat (Cat (Cat (leaf i 7%nat) (leaf i 6%nat)) (Cat (leaf i 5%nat) (leaf i 4%nat))) (Cat (Cat (leaf i 3%nat) (leaf i 2%nat)) (Cat (leaf i 1%nat) (leaf i 0%nat)))))).
Definition detect q a:=VExprBinOp VBinEq (tap_expr 12 (t q 43 31)) (RV.lit 12 a).
Definition clause i n:=
 drives (probe i n) 1 (detect (queue (StqFastTypePins.port i)) (nth n addresses 0)) /\
 seek (terms i) (Z.of_nat n) 1=Some (id (probe i n),0).
Definition check f i:=
 ArbCheck.drives_b f (snd (mark i)) 1 (VExprUniOp VUniOr (expr (terms i))) &&
 GprLastImmPins.well_b f (terms i) && (width_of_tree (terms i)=?21) &&
 forallb (fun n=> ArbCheck.drives_b f (probe i n) 1 (detect (queue (StqFastTypePins.port i)) (nth n addresses 0)) &&
 match seek (terms i) (Z.of_nat n) 1 with
 | Some (k,b)=> (k=?id (probe i n)) && (b=?0)
 | _=> false end) (seq 0 21).
Lemma cert:forallb (check (WbRobMask.cache GprLastImmPins.pages)) (seq 0 8)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma correct ps l w e:ArbCheck.drives_b (WbRobMask.cache ps) l w e=true -> drives l w e.
Proof.
  unfold ArbCheck.drives_b,drives. rewrite WbRobMask.cache_ok.
  destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ArbCheck.sound _ _ X).
Qed.
Lemma pins i:(i<8)%nat ->
 drives (snd (mark i)) 1 (VExprUniOp VUniOr (expr (terms i))) /\
 well (terms i) /\ width_of_tree (terms i)=21 /\ Forall (clause i) (seq 0 21).
Proof.
 intro I. pose proof cert as V. rewrite forallb_forall in V.
 specialize (V i (proj2 (in_seq 8 0 i) ltac:(lia))). unfold check in V.
 apply andb_prop in V as [V D]. apply andb_prop in V as [V C]. apply andb_prop in V as [A B]. apply Z.eqb_eq in C.
 split;[exact (correct _ _ _ _ A)|]. split;[exact (GprLastImmPins.well_ok _ B)|].
 split;[exact C|]. rewrite Forall_forall. intros n J. rewrite forallb_forall in D.
 specialize (D n J). apply andb_prop in D as [E F]. split;[exact (correct _ _ _ _ E)|].
 destruct (seek (terms i) (Z.of_nat n) 1) as [[k b]|];[|discriminate].
 rewrite andb_true_iff,!Z.eqb_eq in F. destruct F as [-> ->]. reflexivity.
Qed.
Lemma indexed a:In a addresses -> exists n,(n<21)%nat /\ nth n addresses 0=a.
Proof.
 intro H. destruct (In_nth addresses a 0 H) as [n [N X]]. exists n. exact (conj N X).
Qed.
Lemma asserted d st i: observed d st -> (i<8)%nat ->
 let q:=queue (StqFastTypePins.port i) in
 In (pick st 12 (t q 43 31)) addresses ->
 PhysicalGuard.read d st (id (snd (mark i))) true.
Proof.
 intros H I q A. destruct (indexed _ A) as (n&N&X).
 destruct (pins i I) as (R&W&V&C).
 specialize (proj1 (Forall_forall _ _) C n (proj2 (in_seq 21 0 n) ltac:(lia))) as [D Y].
 fold q in D. rewrite X in D.
 destruct (StqFastTypePins.each _ I) as (Q&_).
 destruct (good_tap d st H 12 (t q 43 31) ltac:(lia) ltac:(split;[exact Q|cbn [t offset size];lia])) as [B F].
 assert (T:PhysicalGuard.read d st (id (probe i n)) true).
 { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,detect,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in F. rewrite F. set (v:=pick st 12 (t q 43 31)) in *.
   change (value 1 (Z.land ((Z.b2z ((v mod 2^12) =? (v mod 2^12)) mod 2) mod 2) 1)=value 1 1).
   now rewrite Z.eqb_refl. }
 apply (GprLastImmRaw.reduce _ _ H _ _ R W). exact (GprLastImmRaw.nz _ _ _ _ _ W Y T ltac:(lia) ltac:(lia)).
Qed.
End PipelineSeipKnownBus.
