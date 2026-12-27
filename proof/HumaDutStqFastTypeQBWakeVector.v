From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutGprPermitPins.
Import ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStqFastTypeQBWakeBus.
From Huma Require Import HumaDutSelect.
From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQBWakePacked.
From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutResultCheck.
Module StqFastTypeQBWakeVector.
Import StqFastTypeQBWakeBroadcast StqFastTypeQBWakePacked.
Definition loc (f:WbRobMask.lookup_fn) p i :=
 let n:=Z.to_nat i in L (match f p n with Some a=>RV.lhs a | None=>0 end) p n.
Definition ids0:=[7420;7462;7505;7547;7590;7632;7674;7718;7760;7804;7846;7888;7932;7974;8017;8059;8101;8144;8186;8230;8272;8315;8358;8400;8443;8485;8527;8570;8613;8656;8698;8741;8784;8826;8869;8911;8953;8996;9039;9082;9125;9167;9210;9252;9295;9337;9379;9423;9465;9508;9551;9593;9636;9678;9721;9763;9805;9849;9891;9935;9977;10020;10064;10107;10150;10193;10236;10280;10323;10367;10410;10453;10497;10540;10583;10626;10669;10711;10753;10795;10838;10880;10923;10965;11007;11050;11093;11136;11179;11221;11265;11307;11350;11392;11434;11477;11519;11563;11605;11647;11691;11733;11776;11818;11860;11903;11945;11989;12031;12074;12117;12159;12202;12244;12286;12329;12371;12415;12457;12500;12543;12585;12628;12670;12712;12755;12798;12841].
Definition pin0 i:=L (nth (Z.to_nat i) ids0 0) 523 (273+Z.to_nat i)%nat.
Definition group0 f i:=
(Sum (pin0 i) (Sum (loc f 521 (i+(347))) (Sum (loc f 519 (i+(229))) (Sum (loc f 517 (i+(410))) (Sum (loc f 513 (i+(305))) (Sum (loc f 511 (i+(234))) (Sum (loc f 335 (i+(279))) (Sum (loc f 330 (i+(210))) (Sum (loc f 325 (i+(648))) (Sum (loc f 323 (i+(380))) (Sum (loc f 318 (i+(539))) (Sum (if i <? 104 then loc f 309 (i+(441)) else loc f 310 (i+(-104))) (Sum (loc f 306 (i+(671))) (Match (loc f 302 (i+(1052))) (loc f 299 (i+(146))) 0) (Match (loc f 303 (i+(267))) (loc f 299 (i+(578))) 1)) (Match (loc f 303 (i+(699))) (loc f 299 (i+(1010))) 2)) (Match (loc f 303 (i+(1131))) (if i <? 30 then loc f 299 (i+(1442)) else loc f 300 (i+(-30))) 3)) (Match (loc f 16 (i+(982))) (loc f 1 (i+(314))) 4)) (Match (loc f 17 (i+(26))) (loc f 1 (i+(570))) 5)) (Match (loc f 68 (i+(22))) (loc f 1 (i+(826))) 6)) (Match (loc f 68 (i+(303))) (loc f 1 (i+(1082))) 7)) (Match (loc f 509 (i+(194))) (loc f 402 (i+(115))) 8)) (Match (loc f 509 (i+(510))) (loc f 419 (i+(481))) 9)) (Match (loc f 509 (i+(825))) (loc f 442 (i+(54))) 10)) (Match (loc f 509 (i+(1139))) (loc f 456 (i+(119))) 11)) (Match (loc f 510 (i+(147))) (if i <? 67 then loc f 472 (i+(950)) else loc f 473 (i+(-67))) 12)) (Match (loc f 510 (i+(460))) (loc f 485 (i+(260))) 13)).
Definition ids1:=[12852;12864;12876;12887;12899;12910;12922;12933;12944;12956;12967;12979;12990;13001;13013;13024;13036;13047;13058;13070;13081;13093;13104;13115;13127;13138;13150;13162;13173;13185;13196;13208;13219;13230;13242;13254;13266;13277;13288;13300;13311;13323;13334;13345;13357;13368;13380;13391;13402;13414;13425;13437;13448;13459;13471;13482;13494;13505;13516;13528;13540;13552;13563;13574;13586;13597;13609;13620;13631;13644;13655;13667;13678;13689;13701;13713;13724;13736;13747;13759;13771;13782;13794;13805;13817;13829;13840;13852;13863;13875;13887;13898;13910;13921;13933;13945;13956;13968;13979;13991;14003;14014;14026;14037;14049;14061;14072;14084;14095;14107;14119;14130;14142;14153;14165;14177;14188;14200;14211;14223;14235;14246;14258;14269;14281;14293;14304;14317].
Definition pin1 i:=L (nth (Z.to_nat i) ids1 0) 309 (73+Z.to_nat i)%nat.
Definition group1 f i:=
(Sum (pin1 i) (Sum (loc f 306 (i+(257))) (Sum (loc f 302 (i+(533))) (Match (loc f 297 (i+(1022))) (loc f 108 (i+(533))) 14) (Match (loc f 298 (i+(4))) (loc f 108 (i+(819))) 15)) (Match (loc f 298 (i+(284))) (loc f 109 (i+(24))) 16)) (Match (loc f 298 (i+(564))) (loc f 109 (i+(309))) 17)).
Definition pages:=[1;16;17;68;108;109;297;298;299;300;302;303;306;309;310;318;323;325;330;335;402;419;442;456;472;473;485;509;510;511;513;517;519;521;523]%nat.
Definition valid f i:=
 GprPermitFast.shape_b f (pin0 i) 1 && GprPermitFast.shape_b f (pin1 i) 1 &&
 ((i=?0) || (verify f true (RV.lit 7 i) (group0 f i) && verify f true (RV.lit 7 i) (group1 f i))).
Local Definition bitmap:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 540).
Local Lemma verify_ext (f g:WbRobMask.lookup_fn) mode a x :
 (forall p n, f p n = g p n) -> verify f mode a x = verify g mode a x.
Proof.
 intros E. induction x;cbn [verify];unfold StqFastTypeQBDMask.drives_b,GprPermitFast.shape_b;rewrite !E;congruence.
Qed.
Local Lemma valid_ext (f g:WbRobMask.lookup_fn) i :
 (forall p n, f p n = g p n) -> valid f i = valid g i.
Proof.
 intros E.
 assert (K:forall p n,loc f p n = loc g p n) by (intros;unfold loc;now rewrite E).
 unfold valid,GprPermitFast.shape_b. rewrite !E,!(verify_ext f g _ _ _ E).
 assert (A:group0 f i=group0 g i) by (unfold group0;now rewrite !K).
 assert (B:group1 f i=group1 g i) by (unfold group1;now rewrite !K).
 now rewrite A,B.
Qed.
Local Lemma grid_ext (f g:WbRobMask.lookup_fn) ns :
 (forall p n, f p n = g p n) ->
 forallb (fun i=>valid f (Z.of_nat i)) ns=forallb (fun i=>valid g (Z.of_nat i)) ns.
Proof.
 intro E. induction ns as [|u ns IH];[reflexivity|].
 cbn [forallb]. now rewrite (valid_ext f g _ E),IH.
Qed.
Local Lemma memo_cert : let f:=ResultCheck.cache bitmap in forallb (fun i=>valid f (Z.of_nat i)) (seq 0 128)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cert : let f:=WbRobMask.cache pages in forallb (fun i=>valid f (Z.of_nat i)) (seq 0 128)=true.
Proof.
 cbv zeta. rewrite (grid_ext _ (ResultCheck.cache bitmap));[exact memo_cert|].
 intros p n. rewrite WbRobMask.cache_ok,ResultCheck.cache_ok. reflexivity.
Qed.
Lemma all i : 0<=i<128 -> valid (WbRobMask.cache pages) i=true.
Proof.
 intro I. rewrite <-(Z2Nat.id i) by lia. apply (proj1 (forallb_forall (fun k=>valid (WbRobMask.cache pages) (Z.of_nat k)) (seq 0 128)) cert).
 apply in_seq;lia.
Qed.
Definition bus:=L 14319 524 436.
Lemma root_pin : drives bus 128 (VExprBinOp VBinBOr (bundle pin0) (bundle pin1)).
Proof. vm_compute;reflexivity. Qed.
Theorem source d st v : observed d st -> 0<v<128 -> StqFastTypeQBWakeBus.awakened st v=true ->
 event st v.
Proof.
 intros H V. change (Z.testbit (word st (id bus)) v=true -> event st v).
 assert (S0:forall i,0<=i<128 -> atwidth (pin0 i) 1 /\ atwidth (pin1 i) 1).
 { intros i I. pose proof (all _ I) as T. destruct (andb_prop _ _ T) as [Z _].
   destruct (andb_prop _ _ Z) as [X Y]. exact (conj (GprPositiveMask.width _ _ _ X) (GprPositiveMask.width _ _ _ Y)). }
 rewrite (trace _ _ _ _ _ H root_pin S0 v ltac:(lia)),orb_true_iff.
 pose proof (all v ltac:(lia)) as T. destruct (andb_prop _ _ T) as [_ U].
 rewrite (proj2 (Z.eqb_neq v 0) ltac:(lia)),orb_false_l in U. destruct (andb_prop _ _ U) as [X Y].
 assert (G:Select.good d st 7 (RV.lit 7 v) v) by (split;[lia|reflexivity]).
 intros [A|A];[exact (proj2 (checked H _ _ _ _ _ G X) A)|exact (proj2 (checked H _ _ _ _ _ G Y) A)].
Qed.
End StqFastTypeQBWakeVector.
