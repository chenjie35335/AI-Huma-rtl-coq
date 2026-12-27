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

From Huma Require Import HumaDutGprPermitPins HumaDutLoadCore.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutSelect.
From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutResultCheck.
Module NpcDeepLdIqBusyClear.

Import StqFastTypeQBWakeBroadcast.
Definition loc (f:WbRobMask.lookup_fn) p i :=
 let n:=Z.to_nat i in L (match f p n with Some a=>RV.lhs a | None=>0 end) p n.
Definition ids:=[225590;225694;225798;225903;226006;226109;226213;226316;226420;226524;226628;226733;226836;226940;227044;227148;227252;227357;227463;227569;227674;227779;227885;227991;228095;228198;228303;228407;228510;228614;228718;228823;228926;229029;229134;229238;229342;229445;229548;229652;229755;229859;229963;230069;230175;230280;230385;230491;230597;230702;230806;230910;231015;231118;231221;231326;231430;231534;231638;231742;36;139;244;348;451;555;659;764;867;972;1077;1182;1287;1392;1498;1604;1711;1816;1921;2027;2133;2238;2343;2448;2553;2656;2760;2864;2968;3072;3175;3280;3384;3487;3591;3695;3800;3903;4006;4111;4215;4319;4423;4528;4633;4738;4844;4950;5056;5161;5266;5373;5479;5584;5689;5795;5901;6006;6111;6217;6323;6429;6534;6640;6746;6851;6956;7062].
Definition pin i:=L (nth (Z.to_nat i) ids 0) 541 (Z.to_nat (i+(if i <? 61 then 132 else -20))).
Definition group f i:=
(Sum (pin i) (Sum (if i <? 61 then loc f 539 (1*i+(786)) else loc f 539 (1*i+(634))) (Sum (if i <? 61 then loc f 538 (1*i+(215)) else loc f 538 (1*i+(63))) (Sum (if i <? 61 then loc f 535 (1*i+(398)) else loc f 535 (1*i+(246))) (Sum (if i <? 61 then loc f 532 (1*i+(857)) else loc f 532 (1*i+(-15))) (Sum (if i <? 61 then loc f 528 (1*i+(50)) else loc f 527 (1*i+(148))) (Sum (if i <? 61 then loc f 526 (1*i+(189)) else loc f 525 (1*i+(230))) (Sum (if i <? 61 then loc f 524 (1*i+(461)) else loc f 524 (1*i+(308))) (Sum (if i <? 61 then loc f 523 (1*i+(425)) else loc f 523 (1*i+(145))) (Sum (if i <? 61 then loc f 521 (1*i+(499)) else loc f 521 (1*i+(219))) (Sum (if i <? 61 then loc f 519 (1*i+(381)) else loc f 519 (1*i+(101))) (Sum (if i <? 61 then loc f 517 (1*i+(562)) else loc f 517 (1*i+(282))) (Sum (if i <? 61 then loc f 513 (1*i+(457)) else loc f 513 (1*i+(177))) (Sum (if i <? 61 then loc f 511 (1*i+(386)) else loc f 511 (1*i+(106))) (Sum (if i <? 61 then loc f 348 (1*i+(733)) else loc f 348 (1*i+(581))) (Sum (if i <? 61 then loc f 346 (1*i+(682)) else loc f 346 (1*i+(530))) (Sum (if i <? 61 then loc f 343 (1*i+(623)) else loc f 343 (1*i+(471))) (Sum (if i <? 61 then loc f 339 (1*i+(785)) else loc f 339 (1*i+(633))) (Sum (if i <? 61 then loc f 335 (1*i+(431)) else loc f 335 (1*i+(151))) (Sum (if i <? 61 then loc f 330 (1*i+(362)) else loc f 330 (1*i+(82))) (Sum (if i <? 61 then loc f 325 (1*i+(800)) else loc f 325 (1*i+(520))) (Sum (if i <? 61 then loc f 323 (1*i+(532)) else loc f 323 (1*i+(252))) (Sum (if i <? 61 then loc f 318 (1*i+(691)) else loc f 318 (1*i+(411))) (Sum (if i <? 61 then loc f 310 (1*i+(48)) else loc f 309 (1*i+(313))) (Sum (if i <? 19 then loc f 306 (1*i+(823)) else if i <? 61 then loc f 307 (1*i+(-19)) else loc f 306 (1*i+(543))) (Match (if i <? 61 then loc f 303 (2*i+(11)) else loc f 302 (2*i+(796))) (if i <? 61 then loc f 299 (2*i+(322)) else loc f 299 (2*i+(-110))) 0) (Match (if i <? 61 then loc f 303 (2*i+(443)) else loc f 303 (2*i+(11))) (if i <? 61 then loc f 299 (2*i+(754)) else loc f 299 (2*i+(322))) 1)) (Match (if i <? 61 then loc f 303 (2*i+(875)) else loc f 303 (2*i+(443))) (if i <? 61 then loc f 299 (2*i+(1186)) else loc f 299 (2*i+(754))) 2)) (Match (if i <? 32 then loc f 303 (2*i+(1307)) else if i <? 61 then loc f 304 (2*i+(-63)) else loc f 303 (2*i+(875))) (if i <? 61 then loc f 300 (2*i+(146)) else loc f 299 (2*i+(1186))) 3)) (Match (if i <? 61 then loc f 303 (2*i+(12)) else loc f 302 (2*i+(797))) (if i <? 61 then loc f 299 (2*i+(323)) else loc f 299 (2*i+(-109))) 0)) (Match (if i <? 61 then loc f 303 (2*i+(444)) else loc f 303 (2*i+(12))) (if i <? 61 then loc f 299 (2*i+(755)) else loc f 299 (2*i+(323))) 1)) (Match (if i <? 61 then loc f 303 (2*i+(876)) else loc f 303 (2*i+(444))) (if i <? 61 then loc f 299 (2*i+(1187)) else loc f 299 (2*i+(755))) 2)) (Match (if i <? 31 then loc f 303 (2*i+(1308)) else if i <? 61 then loc f 304 (2*i+(-62)) else loc f 303 (2*i+(876))) (if i <? 61 then loc f 300 (2*i+(147)) else loc f 299 (2*i+(1187))) 3)) (Match (if i <? 61 then loc f 16 (1*i+(1110)) else loc f 16 (1*i+(854))) (if i <? 61 then loc f 1 (1*i+(442)) else loc f 1 (1*i+(186))) 4)) (Match (if i <? 61 then loc f 17 (1*i+(154)) else if i <? 102 then loc f 16 (1*i+(1110)) else loc f 17 (1*i+(-102))) (if i <? 61 then loc f 1 (1*i+(698)) else loc f 1 (1*i+(442))) 5)) (Match (if i <? 61 then loc f 68 (1*i+(174)) else if i <? 106 then loc f 67 (1*i+(529)) else loc f 68 (1*i+(-106))) (if i <? 61 then loc f 1 (1*i+(954)) else loc f 1 (1*i+(698))) 6)) (Match (if i <? 61 then loc f 68 (1*i+(455)) else loc f 68 (1*i+(175))) (if i <? 61 then loc f 1 (1*i+(1210)) else loc f 1 (1*i+(954))) 7)) (Match (if i <? 61 then loc f 509 (1*i+(346)) else loc f 509 (1*i+(66))) (if i <? 61 then loc f 402 (1*i+(380)) else loc f 402 (1*i+(-15))) 8)) (Match (if i <? 61 then loc f 509 (1*i+(662)) else loc f 509 (1*i+(382))) (if i <? 61 then loc f 419 (1*i+(745)) else loc f 419 (1*i+(351))) 9)) (Match (if i <? 61 then loc f 509 (1*i+(977)) else loc f 509 (1*i+(697))) (if i <? 61 then loc f 442 (1*i+(318)) else if i <? 76 then loc f 441 (1*i+(1014)) else loc f 442 (1*i+(-76))) 10)) (Match (if i <? 15 then loc f 509 (1*i+(1291)) else if i <? 61 then loc f 510 (1*i+(-15)) else loc f 509 (1*i+(1011))) (if i <? 61 then loc f 456 (1*i+(383)) else loc f 456 (1*i+(-11))) 11)) (Match (if i <? 61 then loc f 510 (1*i+(299)) else loc f 510 (1*i+(19))) (if i <? 61 then loc f 473 (1*i+(196)) else loc f 472 (1*i+(820))) 12)) (Match (if i <? 61 then loc f 510 (1*i+(612)) else loc f 510 (1*i+(332))) (if i <? 61 then loc f 486 (1*i+(92)) else loc f 485 (1*i+(130))) 13)) (Disabled (if i <? 61 then loc f 16 (4*i+(652)) else if i <? 77 then loc f 1 (4*i+(1027)) else loc f 2 (4*i+(-307))) (if i <? 61 then loc f 0 (4*i+(486)) else loc f 0 (4*i+(-244))))) (Disabled (if i <? 61 then loc f 16 (4*i+(653)) else if i <? 77 then loc f 1 (4*i+(1028)) else loc f 2 (4*i+(-306))) (if i <? 61 then loc f 0 (4*i+(487)) else loc f 0 (4*i+(-243))))) (Disabled (if i <? 61 then loc f 16 (4*i+(654)) else if i <? 77 then loc f 1 (4*i+(1029)) else loc f 2 (4*i+(-305))) (if i <? 61 then loc f 0 (4*i+(488)) else loc f 0 (4*i+(-242))))) (Disabled (if i <? 61 then loc f 16 (4*i+(655)) else if i <? 76 then loc f 1 (4*i+(1030)) else loc f 2 (4*i+(-304))) (if i <? 61 then loc f 0 (4*i+(489)) else loc f 0 (4*i+(-241))))) (Match (if i <? 61 then loc f 297 (1*i+(1174)) else loc f 297 (1*i+(894))) (if i <? 61 then loc f 108 (1*i+(690)) else loc f 108 (1*i+(405))) 14)) (Match (if i <? 60 then loc f 298 (1*i+(156)) else if i <? 124 then loc f 297 (1*i+(1175)) else loc f 298 (1*i+(-124))) (if i <? 60 then loc f 108 (1*i+(976)) else loc f 108 (1*i+(691))) 15)) (Match (if i <? 60 then loc f 298 (1*i+(436)) else loc f 298 (1*i+(156))) (if i <? 60 then loc f 109 (1*i+(181)) else if i <? 104 then loc f 108 (1*i+(976)) else loc f 109 (1*i+(-104))) 16)) (Match (if i <? 60 then loc f 298 (1*i+(716)) else loc f 298 (1*i+(436))) (if i <? 60 then loc f 109 (1*i+(466)) else loc f 109 (1*i+(181))) 17)).
Definition pages:=[0;1;2;16;17;67;68;108;109;297;298;299;300;302;303;304;306;307;309;310;318;323;325;330;335;339;343;346;348;402;419;441;442;456;472;473;485;486;509;510;511;513;517;519;521;523;524;525;526;527;528;532;535;538;539;541]%nat.

Definition valid f i:=
 GprPermitFast.shape_b f (pin i) 1 && ((i=?0) || verify f false (RV.lit 7 i) (group f i)).
Local Definition bitmap:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 543).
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
 assert (G:group f i=group g i).
 { unfold group. repeat lazymatch goal with
    | |- Sum _ _ _ = _ => apply f_equal3
    | |- Match _ _ _ = _ => apply f_equal3
    | |- Disabled _ _ = _ => apply f_equal2
    | |- (if ?b then _ else _) = _ => destruct b
    | |- loc f _ _ = _ => exact (K _ _)
    | |- _ => reflexivity
   end. all: try (now rewrite !K). }
 now rewrite G.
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

Lemma width i : 0<=i<128 -> atwidth (pin i) 1.
Proof. intro I. exact (GprPositiveMask.width _ _ _ (proj1 (andb_prop _ _ (all i I)))). Qed.
Lemma source d st i : observed d st -> 0<i<128 -> flag st (id (pin i))=true -> event st i.
Proof.
 intros H I. destruct (andb_prop _ _ (all i ltac:(lia))) as [_ T].
 rewrite (proj2 (Z.eqb_neq i 0) ltac:(lia)),orb_false_l in T.
 assert (G:Select.good d st 7 (RV.lit 7 i) i) by (split;[lia|reflexivity]).
 exact (proj2 (checked H _ _ _ _ _ G T)).
Qed.
End NpcDeepLdIqBusyClear.
