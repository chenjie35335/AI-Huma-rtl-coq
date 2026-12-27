From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaNative HumaDutStq HumaDutStqUpdate HumaDutLdOwnerPins
 HumaDutExLoadAgCheck HumaDutExLoadAgPins HumaDutExLoadArray.
Import Stq StqUpdate LdOwnerPins ExLoadAgCheck ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutNpcDeepLdDefer.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuMark
 HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutStore.
Import NativeStore.
Module PipelineLoadPaPins.
Definition refs:list (Z*Z):=[(6613175951363,6013259469190);
(6610005055562,6005810385282);
(6606951602068,5998948503936);
(6603612935885,5991734301054);
(6600442041872,5984687870332);
(6596767831349,5977121345914);
(6593378833515,5969638707576);
(6590140830634,5962088960374);
(6586768610017,5954438549876);
(6583782265391,5946905579890);
(6580712034680,5939741708656);
(6577541140667,5932577837422);
(6574521241607,5925682401642);
(6571216128069,5918451421544);
(6568162674575,5911589540198);
(6564538795703,5903922352484);
(6561133020652,5896422936930);
(6557861463337,5888957075808);
(6554489242720,5881155670366);
(6551553229745,5873706586460);
(6548516553468,5866173616474);
(6545429545540,5858841973080);
(6542376092046,5851980091732);
(6539020648646,5845000769874);
(6536017526803,5838289883472);
(6532494309445,5830840799566);
(6528987871092,5823190389068);
(6525783422645,5815724527946);
(6522444756462,5808007008584);
(6519441634619,5800490815814);
(6516472067210,5792773296452);
(6513485722584,5785575870786);
(6510314828571,5778596548926);
(6506892276303,5771315237180);
(6503855600026,5764621127994);
(6500248498371,5757205598520);
(6496742058086,5749941063990);
(6493403391903,5742743638324);
(6490031171286,5735110005042);
(6487011272226,5727610589488);
(6478874321981,5712443986222);
(6434632798878,5623994503468);
(6406077973716,5547742056740);
(6374620689995,5452162257184);
(6347626147842,5359367475486);
(6318903550530,5264223883548);
(6289996403832,5167939440922);
(6262565652229,5076688163096);
(6235302674604,4986024087830);
(6225605441391,4896567972116);
(6204919132830,4805199253778);
(6167153615566,4725473923344);
(6158060363952,4678514495756);
(6138833671443,4588890607882);
(6620574704060,6027738206472);
(6587020268272,5954857980292);
(6554422133852,5880534913388);
(6522344093160,5806362841430);
(6489813067465,5732475982144);
(6231779457247,4971008479530);
(6485065115054,5714121707790);
(6432300765715,5619649204520);
(6429247312221,5612032348454);
(6423492726790,5596664418594)].
Definition decode n:=NpcDeepLdIqLsuMark.pin (NpcDeepLdEval.cell n).
Definition unused_pa q:=decode (fst (nth (Z.to_nat q) refs (0,0))).
Definition new_pa q:=decode (snd (nth (Z.to_nat q) refs (0,0))).
Definition tl q:=NpcDeepLdIqLsuMark.pin (NpcDeepLdIqLsuDataPins.port q 16%nat).
Definition mmio q:=NpcDeepLdIqLsuMark.pin (NpcDeepLdDefer.lookup q 7).
Definition merged q:=VExprCond (slice (tl q) 35 34 1)
  (join 34 33 (RV.lit 1 1) (slice (tl q) 35 0 33))
  (join 34 1 (slice (gate (route q)) 75 0 33) (ref (mmio q))).
Definition alt q:=VExprCond (ref (alloc (LdOwnerPins.route q))) (ref (unused_pa q)) (ref (new_pa q)).
Definition test q:=lineb inp_cache (unused_pa q) 34 false (RV.lit 1 0) &&
 widthb cache (tl q) 35 && widthb cache (mmio q) 1 &&
 routeb cache (new_pa q) 34 (merged q) && routeb cache (extra (route q)) 34 (alt q).
Lemma all: forallb (fun n=>test (Z.of_nat n)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins q:0<=q<64 ->
 row_at inputs (pg (unused_pa q)) (ix (unused_pa q)) =
   Some (RV.Eqn (id (unused_pa q)) 34 false None (RV.resize 34 (RV.lit 1 0))) /\
 member (row_at cells) (tl q) 35 /\ member (row_at cells) (mmio q) 1 /\
 route_eq (row_at cells) (new_pa q) 34 (merged q) /\
 route_eq (row_at cells) (extra (route q)) 34 (alt q).
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) all (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 unfold test in T. rewrite !andb_true_iff in T. destruct T as [[[[X Y] U] V] W].
 split;[rewrite <-inp_cached; exact (line_ok _ _ _ _ _ X)|].
 pose proof (member_ok _ _ _ Y) as A. pose proof (member_ok _ _ _ U) as C.
 pose proof (route_ok _ _ _ _ V) as D. pose proof (route_ok _ _ _ _ W) as E.
 unfold member,route_eq in *. rewrite !cached in A,C,D,E. tauto.
Qed.
End PipelineLoadPaPins.
