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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutResultCheck.
Module NpcDeepJalIbAgeField.
Import WbRobMask WbRobRest WbRobRetained.
Inductive field := Last.
Definition width a := match a with Last=>1 end.
Definition off a := match a with Last=>75 end.
Definition delta a := match a with Last=>10 end.
Definition key n a := SqNextEntries.start (n mod 8) (n/8) + delta a.
Definition pin n a :=
 let k:=key n a in
 if k <? 257568 then L k 863 (Z.to_nat (k-256082))
 else if k <? 259059 then L k 864 (Z.to_nat (k-257568))
 else L k 865 (Z.to_nat (k-259059)).
Definition pos n:=(n mod 8*16+n/8)%nat.
Definition gate n:=L (nth n [321863;318530;315297;311949;308702;305416;302110;298863;321659;318321;315085;311749;308487;305226;301901;298651;321451;318127;314880;311561;308272;305037;301688;298441;321243;317918;314673;311368;308064;304837;301486;298236;321037;317712;314465;311157;307855;304626;301284;298030;320824;317503;314250;310956;307648;304414;301078;297821;320620;317313;314035;310765;307441;304205;300864;297604;320417;317125;313826;310575;307231;303997;300674;297392;320212;316921;313618;310373;307017;303786;300483;297183;320004;316714;313412;310162;306823;303582;300278;296975;319787;316520;313201;309952;306615;303378;300073;296765;319574;316329;312991;309740;306411;303167;299879;296556;319367;316130;312777;309535;306208;302951;299689;296343;319160;315924;312568;309322;306019;302737;299491;296135;318951;315715;312365;309120;305825;302528;299285;295938;318741;315507;312155;308912;305617;302321;299074;295731] 0) 297 (826+pos n).
Definition mark n:=L (nth n [58839;62704;66582;70515;74414;78211;82048;85957;59081;62946;66826;70759;74658;78443;82289;86200;59327;63186;67073;71005;74895;78673;82530;86444;59573;63425;67319;71251;75135;78908;82774;86686;59812;63664;67565;71497;75376;79142;83019;86930;60052;63904;67811;71743;75615;79377;83262;87174;60291;64147;68057;71989;75859;79620;83508;87418;60530;64393;68303;72235;76105;79865;83754;87662;60769;64633;68549;72481;76338;80106;84005;87906;61016;64872;68793;72720;76577;80348;84249;88150;61260;65111;69040;72959;76809;80590;84493;88394;61499;65350;69286;73204;77044;80831;84735;88637;61739;65590;69530;73445;77277;81072;84980;88880;61978;65849;69777;73682;77511;81316;85224;89124;62217;66098;70023;73926;77745;81560;85468;89368;62460;66343;70269;74168;77979;81804;85712;89612] 0) 296 (122+2*pos n).
Definition redirect n:=L (id (mark n)-1) 10 (1215+pos n).
Definition fragment t a := ReadZero.t (gated t) 146 (off a).
Definition connections (f:lookup_fn) n t a :=
  let l:=pin n a in let w:=width a in
  ArbBus.field (packed t) (off a) w = Some (Some (tapped (gate n) w)) /\
  f (ReadZero.page l) (idx l) = Some (RV.Eqn (id l) w true None
    (RV.resize w (tap_expr w (fragment t a)))).
Fixpoint rows f n ts :=
  match ts with [] => True | t::us => connections f n t Last /\ rows f (S n) us end.
Local Notation memo := (cache [863;864;865]%nat).
Lemma append n xs ys :
  rows memo n xs -> rows memo (n+List.length xs) ys -> rows memo n (xs ++ ys)%list.
Proof.
  revert n. induction xs as [|x xs IH];intros n A B.
  - rewrite Nat.add_0_r in B. exact B.
  - cbn [List.length] in B. rewrite Nat.add_succ_r in B. destruct A as [C D].
    exact (conj C (IH (S n) D B)).
Qed.
Local Definition connection_b (f:lookup_fn) n t a :=
  let l:=pin n a in
  match ArbBus.field (packed t) (off a) (width a) with
  | Some (Some (Tap k u None p i)) =>
    (k =? id (gate n)) && (u =? width a) && Nat.eqb p (ReadZero.page (gate n)) && Nat.eqb i (idx (gate n))
  | _=>false end &&
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j w true None e) =>
    (j =? id l) && (w =? width a) && ResultCheck.same e (RV.resize (width a) (tap_expr (width a) (fragment t a)))
  | _=>false end.
Local Lemma connection_ok f n t a : connection_b f n t a=true -> connections f n t a.
Proof.
  unfold connection_b,connections. cbv zeta. intro C. apply andb_prop in C as [A B]. split.
  - destruct (ArbBus.field _ _ _) as [[[k u [x|] p i]|]|];try discriminate.
    rewrite !andb_true_iff,!Nat.eqb_eq,!Z.eqb_eq in A.
    destruct A as [[[-> ->] ->] ->]. reflexivity.
  - destruct (f _ _) as [[j w [] [x|] e]|];try discriminate.
    rewrite !andb_true_iff,!Z.eqb_eq in B. destruct B as [[-> ->] E].
    now rewrite (ResultCheck.sound _ _ E).
Qed.
Local Fixpoint check_rows f n ts :=
 match ts with []=>true | t::us=>connection_b f n t Last && check_rows f (S n) us end.
Local Lemma checks f n ts : check_rows f n ts=true -> rows f n ts.
Proof.
 revert n. induction ts as [|x xs IH];intros n H;[exact I|].
 cbn [check_rows] in H. apply andb_prop in H as [A B].

 exact (conj (connection_ok _ _ _ _ A) (IH _ B)).
Qed.
Lemma checked : rows memo O WbRobEdge.tails.
Proof.
  assert (E:(let f:=memo in check_rows f O WbRobEdge.tails)=true) by (vm_compute;reflexivity).
  exact (checks _ _ _ E).
Qed.
Lemma at_n n xs i r a :
  rows memo n xs -> nth_error xs i = Some r -> connections (row_at cells) (n+i) r a.
Proof.
  revert n i. induction xs as [|x xs IH];intros n [|i] A R;try discriminate.
  - injection R as ->. rewrite Nat.add_0_r.
    destruct A as [A _]. assert (C : connections memo n r a) by (destruct a;assumption).
    destruct C as [P Q]. split;[exact P|]. rewrite cache_ok in Q. exact Q.
  - rewrite Nat.add_succ_r. exact (IH (S n) i (proj2 A) R).
Qed.
Lemma pin_id n a : id (pin n a) = key n a.
Proof. unfold pin. repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity. Qed.
End NpcDeepJalIbAgeField.
