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

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutGprPermitPins HumaDutLoadCore
 HumaDutReadRoute.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutSelect.
From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutResultCheck.
Module NpcDeepLdIqBusySet.

Import StqFastTypeQBWakeBroadcast.
Definition loc (f:WbRobMask.lookup_fn) p i :=
 let n:=Z.to_nat i in L (match f p n with Some a=>RV.lhs a | None=>0 end) p n.
Definition enables:=[(L 225489 444 74);(L 225492 457 1);(L 225495 459 114);(L 225498 459 174);(L 225502 459 234);(L 225505 460 7);(L 225508 460 67);(L 225511 460 143)].
Definition names:=[(L 235505 848 864);(L 235540 848 899);(L 235575 848 934);(L 235610 848 969);(L 235645 848 1004);(L 235680 848 1039);(L 235715 848 1074);(L 235750 848 1109)].
Definition ids:=[225614;225719;225823;225926;226030;226133;226237;226340;226443;226548;226652;226757;226860;226963;227068;227172;227276;227381;227487;227593;227698;227803;227909;228015;228119;228222;228326;228431;228534;228638;228742;228846;228950;229053;229158;229262;229365;229469;229572;229676;229779;229882;229987;230093;230199;230304;230410;230516;230621;230726;230831;230935;231038;231142;231246;231351;231454;231557;231662;231766;60;163;267;372;475;579;683;787;891;996;1101;1206;1311;1416;1523;1629;1735;1840;1945;2051;2157;2262;2367;2472;2577;2680;2783;2888;2992;3096;3199;3303;3408;3511;3616;3720;3823;3927;4031;4136;4239;4342;4447;4552;4657;4762;4868;4974;5080;5186;5291;5397;5503;5608;5713;5819;5925;6030;6135;6242;6348;6453;6558;6664;6770;6875;6980;7086].
Definition pin i:=L (nth (Z.to_nat i) ids 0) 478 (Z.to_nat (i+(if i <? 60 then 529 else 401))).
Definition group f i:=
(Sum (pin i) (Sum (if i <? 60 then loc f 475 (1*i+(407)) else loc f 475 (1*i+(279))) (Sum (if i <? 60 then loc f 473 (1*i+(439)) else loc f 473 (1*i+(311))) (Sum (if i <? 60 then loc f 471 (1*i+(182)) else loc f 471 (1*i+(54))) (Sum (if i <? 60 then loc f 468 (1*i+(128)) else loc f 468 (1*i+(0))) (Sum (if i <? 60 then loc f 465 (1*i+(340)) else loc f 465 (1*i+(212))) (Sum (if i <? 60 then loc f 463 (1*i+(295)) else loc f 463 (1*i+(167))) (Match (if i <? 60 then loc f 447 (1*i+(506)) else loc f 447 (1*i+(378))) (if i <? 60 then loc f 0 (1*i+(798)) else loc f 0 (1*i+(670))) 0) (Match (if i <? 6 then loc f 458 (1*i+(491)) else if i <? 60 then loc f 459 (1*i+(-6)) else loc f 458 (1*i+(363))) (if i <? 60 then loc f 0 (1*i+(926)) else loc f 0 (1*i+(798))) 1)) (Match (if i <? 60 then loc f 464 (1*i+(18)) else if i <? 110 then loc f 463 (1*i+(344)) else loc f 464 (1*i+(-110))) (if i <? 60 then loc f 0 (1*i+(1054)) else loc f 0 (1*i+(926))) 2)) (Match (if i <? 60 then loc f 464 (1*i+(146)) else loc f 464 (1*i+(18))) (if i <? 60 then loc f 0 (1*i+(1182)) else loc f 0 (1*i+(1054))) 3)) (Match (if i <? 60 then loc f 464 (1*i+(274)) else loc f 464 (1*i+(146))) (if i <? 60 then loc f 0 (1*i+(1310)) else loc f 0 (1*i+(1182))) 4)) (Match (if i <? 60 then loc f 464 (1*i+(402)) else loc f 464 (1*i+(274))) (if i <? 60 then loc f 0 (1*i+(1438)) else loc f 0 (1*i+(1310))) 5)) (Match (if i <? 60 then loc f 464 (1*i+(530)) else loc f 464 (1*i+(402))) (if i <? 60 then loc f 1 (1*i+(59)) else if i <? 69 then loc f 0 (1*i+(1438)) else loc f 1 (1*i+(-69))) 6)) (Match (if i <? 60 then loc f 464 (1*i+(750)) else loc f 464 (1*i+(622))) (if i <? 60 then loc f 1 (1*i+(187)) else loc f 1 (1*i+(59))) 7)).
Definition pages:=[0;1;447;458;459;463;464;465;468;471;473;475;478]%nat.

Import StqFastTypeQBDMask.
Definition en m:=nth m enables (L 0 0 0).
Definition nm m:=nth m names (L 0 0 0).
Lemma shaped m : (m<8)%nat -> atwidth (en m) 1 /\ atwidth (nm m) 7 /\ id (nm m)=235505+35*Z.of_nat m.
Proof. intro M. do 8 (destruct m;[vm_compute; repeat split|]);lia. Qed.
Fixpoint lanes t : list nat:=match t with Match k c i=>[i] | Disabled _ _=>[] |Sum _ l r=>lanes l++lanes r end.
Fixpoint ok f a t:=match t with
 | Match k c i=>Nat.ltb i 8 && drives_b f c 1 (VExprBinOp VBinEq (op (nm i)) a) &&
   drives_b f k 1 (meet false (op (en i)) (op c))
 | Disabled k c=>false
 | Sum k l r=>drives_b f k 1 (plus false (op (root l)) (op (root r))) &&
    ok f a l && ok f a r
 end.
Definition valid f i:=GprPermitFast.shape_b f (pin i) 1 && ((i=?0) || ok f (RV.lit 7 i) (group f i)).
Local Definition bitmap:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 543).
Local Lemma verify_ext (f g:WbRobMask.lookup_fn) a x :
 (forall p n, f p n = g p n) -> ok f a x = ok g a x.
Proof.
 intros E. induction x;cbn [ok];unfold StqFastTypeQBDMask.drives_b,GprPermitFast.shape_b;try rewrite !E;congruence.
Qed.
Local Lemma valid_ext (f g:WbRobMask.lookup_fn) i :
 (forall p n, f p n = g p n) -> valid f i = valid g i.
Proof.
 intros E.
 assert (K:forall p n,loc f p n = loc g p n) by (intros;unfold loc;now rewrite E).
 unfold valid,GprPermitFast.shape_b. rewrite !E,!(verify_ext f g _ _ E).
 unfold group. destruct (i <? 60); now rewrite !K.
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

Lemma checked d st ps a v t :
 observed d st -> Select.good d st 7 a v -> ok (WbRobMask.cache ps) a t=true ->
 atwidth (root t) 1 /\ (forall m, In m (lanes t) -> flag st (id (en m))=true -> word st (id (nm m))=v -> flag st (id (root t))=true).
Proof.
 intros H T. induction t as [k c i|k c|k l IH r IR];cbn [ok lanes root];try discriminate;rewrite !andb_true_iff.
 - intros [[I B] K]. apply Nat.ltb_lt in I. destruct (shaped i I) as [D [E _]].
   apply drives_ok in B,K. split;[exact (width_of _ _ _ K)|].
   pose proof (equal H _ _ _ _ _ B (PhysicalPc.get _ _ H _ _ _ _ E) T) as C.
   pose proof (masked H _ _ _ _ _ _ K (tap_bit _ _ H _ _ _ D) C) as F.
   intros m [<-|[]] V P. rewrite (ReadRoute.bit_value _ _ _ _ F), V, P,Z.eqb_refl. reflexivity.
 - intros [[K B] C]. apply drives_ok in K. split;[exact (width_of _ _ _ K)|].
   destruct (IH B) as [U A]. destruct (IR C) as [V D].
   pose proof (merged H _ _ _ _ _ _ K (tap_bit _ _ H _ _ _ U) (tap_bit _ _ H _ _ _ V)) as F.
   intros m X P Q. rewrite (ReadRoute.bit_value _ _ _ _ F),orb_true_iff. apply in_app_or in X. destruct X; eauto.
Qed.
Lemma target d st i m : observed d st -> 0<i<128 -> (m<8)%nat ->
 flag st (id (en m))=true -> word st (235505+35*Z.of_nat m)=i -> flag st (id (pin i))=true.
Proof.
 intros H I M. destruct (andb_prop _ _ (all i ltac:(lia))) as [_ T].
 rewrite (proj2 (Z.eqb_neq i 0) ltac:(lia)),orb_false_l in T.
 assert (G:Select.good d st 7 (RV.lit 7 i) i) by (split;[lia|reflexivity]).
 rewrite <-(proj2 (proj2 (shaped m M))).
 apply (proj2 (checked _ _ _ _ _ _ H G T) m). change (In m (seq 0 8)). apply in_seq;lia.
Qed.
End NpcDeepLdIqBusySet.
