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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutCsrPathSnapEnable
 HumaDutStqFastTypeQBFireRoute HumaDutStqFastTypeQBTagReplay HumaDutStqFastTypeQBTagPort
 HumaDutStqFastTypeFlow.
Module CsrPathSnapClaim.
Import CsrPathFreeChoice StqFastTypeQBTagPort CsrPathSnapEnable.
Definition tree:=[[L 168098 527 181;L 168095 17 312;L 168085 2 332;L 168090 2 333];
[L 168298 527 184;L 168289 18 2;L 168278 2 544;L 168283 2 545];
[L 168397 527 187;L 168396 18 110;L 168394 2 762;L 168395 2 763];
[L 168635 527 190;L 168624 19 11;L 168604 2 986;L 168613 2 987];
[L 168775 527 193;L 168771 19 119;L 168763 2 1216;L 168767 2 1217];
[L 168933 527 196;L 168930 20 26;L 168923 3 52;L 168926 3 53];
[L 169093 527 199;L 169089 20 134;L 169081 3 294;L 169085 3 295];
[L 169251 527 203;L 169247 21 40;L 169240 3 541;L 169243 3 542]].
Definition link i j:=nth j (nth i tree []) StateNextGrant.none.
Definition start i:=link i 0.
Local Open Scope pstring_scope.
Definition codes:=["21851800203382185200020550218522002076821852400209922185260021222218528003005821853000303002185320030547";
"21855400203392185560020551218558002076921856000209932185620021223218564003005921856600303012185680030548";
"21859000203402185920020552218594002077021859600209942185980021224218600003006021860200303022186040030549";
"21862700203412186290020553218631002077121863300209952186350021225218637003006121863900303032186410030550";
"21866300203422186650020554218667002077221866900209962186710021226218673003006221867500303042186780030551";
"21870000203432187020020555218704002077321870600209972187080021227218710003006321871200303052187140030552";
"21873600203442187380020556218740002077421874200209982187440021228218746003006421874800303062187500030553";
"21877200203452187740020557218776002077521877800209992187800021229218782003006521878400303072187860030554";
"21880800203462188100020558218812002077621881400210002188160021230218818003006621882000303082188220030555";
"21884400203472188460020559218848002077721885000210012188520021231218854003006721885600303092188580030556";
"21888000203482188820020560218884002077821888600210022188880021232218890003006821889200303102188940030557";
"21891600203492189180020561218920002077921892200210032189240021233218926003006921892800303112189300030558";
"21895200203502189540020562218956002078021895800210042189600021234218962003007021896400303122189660030559";
"21898800203512189900020563218992002078121899400210052189960021235218998003007121900000303132190020030560";
"21902400203522190260020564219028002078221903000210062190320021236219034003007221903600303142190380030561";
"21906100203532190630020565219065002078321906700210072190690021237219071003007321907300303152190750030562";
"21909700203542190990020566219101002078421910300210082191050021238219107003007421910900303162191110030563";
"21913400203552191360020567219138002078521914000210092191420021239219144003007521914600303172191490030564";
"21917600203562191780020568219181002078621918300210102191850021240219188003007621919000303182191920030565";
"21921900203572192210020569219223002078721922600210112192280021241219230003007721923200303192192350030566";
"21926100203582192640020570219266002078821926800210122192700021242219273003007821927500303202192770030567";
"21930400203592193060020571219308002078921931100210132193130021243219315003007921931800303212193200030568";
"21934500203602193480020572219350002079021935200210142193550021244219357003008021935900303222193620030569";
"21938900203612193910020573219394002079121939600210152193980021245219401003008121940300303232194050030570";
"21943300203622194350020574219437002079221944000210162194420021246219444003008221944600303242194490030571";
"21947500203632194780020575219480002079321948200210172194840021247219487003008321948900303252194910030572";
"21951800203642195200020576219522002079421952500210182195270021248219529003008421953200303262195340030573";
"21955900203652195620020577219564002079521956600210192195690021249219571003008521957300303272195760030574";
"21960200203662196040020578219607002079621960900210202196110021250219614003008621961600303282196180030575";
"21964600203672196480020579219650002079721965300210212196550021251219657003008721965900303292196620030576";
"21968800203682196920020580219694002079821969600210222196980021252219701003008821970300303302197050030577";
"21973200203692197340020581219736002079921973800210232197400021253219742003008921974500303312197470030578"].
Local Close Scope pstring_scope.
Definition cmp q i:=CsrPathSnapPins.pin (nth q codes ""%pstring) i.
Definition eq5 l k:=if k=?0 then not5 (op l) else VExprBinOp VBinEq (op l) (RV.lit 5 k).
Definition cmp5 q i:=eq5 (dport i) (Z.of_nat q).
Definition gate q i:=VExprBinOp VBinBAnd (op (start i)) (op (cmp q i)).
Definition test f q i:=
 ResultCheck.drives_b f (cvt (cmp q i)) 1 (cmp5 q i) &&
 ResultCheck.drives_b f (cvt (pin q i)) 1 (gate q i) &&
 match MatchExtract.seek (bundle q) (Z.of_nat (7-i)) 1 with Some (k,0)=>k=?id (pin q i) | _=>false end.
Definition pages:=map (fun i=>existsb (Nat.eqb i) [2;3;531;532]%nat) (seq 0 533).
Lemma cert:(let f:=ResultCheck.cache pages in forallb (fun q=>forallb (test f q) (seq 0 8)) (seq 0 32))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires q i:(q<32)%nat -> (i<8)%nat ->
 drives (cmp q i) 1 (cmp5 q i) /\ drives (pin q i) 1 (gate q i) /\
 MatchExtract.seek (bundle q) (Z.of_nat (7-i)) 1=Some(id (pin q i),0).
Proof.
 intros Q I. pose proof cert as V. cbv zeta in V.
 apply forallb_forall with (x:=q) in V;[|apply in_seq;lia].
 apply forallb_forall with (x:=i) in V;[|apply in_seq;lia].
 unfold test in V. rewrite !andb_true_iff in V. destruct V as [[A B] C].
 split;[exact (CsrPathSnapPins.wired _ _ _ _ A)|]. split;[exact (CsrPathSnapPins.wired _ _ _ _ B)|].
 destruct (MatchExtract.seek _ _ _) as [[k [|p|p]]|];try discriminate. apply Z.eqb_eq in C. now rewrite C.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma compare l n k:atwidth l 5 -> 0<=k<32 -> drives n 1 (eq5 l k) ->
 PhysicalGuard.read d st (id n) (word st (id l)=?k).
Proof.
 intros W B C. destruct (PhysicalPc.get d st H _ _ _ _ W) as [R T].
 set (v:=word st (id l)) in *.
 apply (compute _ _ H _ _ _ _ _ _ C).
 unfold eq5. destruct (k =? 0) eqn:Z.
 - apply Z.eqb_eq in Z. rewrite Z.
   unfold ev,RV.resize,RV.cast,not5,op,node;cbn [evalExpr].
   fold (rd d st (id l)). unfold ev,node in T. cbn [evalExpr] in T. rewrite T.
   change (value 1 (Z.land ((Z.b2z ((v mod 2^5) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (v =? 0))).
   rewrite (Z.mod_small _ _ R). destruct (v =? 0);reflexivity.
 - unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
   fold (rd d st (id l)). unfold ev,node in T. cbn [evalExpr] in T. rewrite T.
   change (value 1 (Z.land ((Z.b2z (v mod 2^5 =? k mod 2^5) mod 2) mod 2) 1) =
    value 1 (Z.b2z (v =? k))).
   rewrite (Z.mod_small _ _ R), (Z.mod_small k (2^5) ltac:(lia)). destruct (v =? k);reflexivity.
Qed.
Lemma fired i:(i<8)%nat -> PhysicalGuard.read d st (id (start i)) true ->
 let q:=Z.to_nat (StqFastTypeQBTagReplay.dec st i) in flag st (id (en q))=true.
Proof.
 intros I F q. destruct (StqFastTypeQBTagPort.pins _ I) as (_&_&_&_&_&_&D&_).
 assert (Q:(q<32)%nat /\ word st (id (dport i))=Z.of_nat q).
 { pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ D)) as B. change (0<=word st (id (dport i))<32) in B.
   unfold q,StqFastTypeQBTagReplay.dec;lia. }
 destruct Q as [Q T]. destruct (wires _ _ Q I) as (C&E&S0).
 pose proof (compare _ _ (Z.of_nat q) D ltac:(lia) C) as M. rewrite T,Z.eqb_refl in M.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ E F M) as X.
 assert (K:word st (id (pin q i))=1) by (apply Z.eqb_eq;exact (ReadRoute.bit_value _ _ _ _ X)).
 pose proof (proj1 (CsrPathFreeChoice.wiring _ Q)) as W.
 assert (Z:width_of_tree (bundle q)=8) by reflexivity.
 pose proof (MatchExtract.full _ _ _ (Z.of_nat (7-i)) 1 _ H W ltac:(lia) ltac:(lia) ltac:(lia) S0
    (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ E)))) as Y.
 rewrite K in Y.
 pose proof (MatchTree.evaluate _ _ _ H W) as G.
 set (z:=contents st (bundle q)) in *.
 change (good d st 8 (expr (bundle q)) z) in G.
 destruct G as [B A]. change (0<=z<256) in B.
 assert (R:PhysicalGuard.read d st (id (en q)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ (wired _ Q)).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite A.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ R). apply negb_true_iff,Z.eqb_neq. intro Z0.
 rewrite Z0 in Y. unfold MatchExtract.cut,StqWrite.cut,bitSlice in Y. rewrite Z.shiftr_0_l,Z.land_0_l in Y. discriminate.
Qed.
End Run.
End CsrPathSnapClaim.
