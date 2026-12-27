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
From Huma Require Import HumaDutArbRows00
  HumaDutArbRows01
  HumaDutArbRows02
  HumaDutArbRows03
  HumaDutArbRows04
  HumaDutArbRows05
  HumaDutArbRows06
  HumaDutArbRows07
  HumaDutArbRows08
  HumaDutArbRows09
  HumaDutArbRows10
  HumaDutArbRows11
  HumaDutArbRows12
  HumaDutArbRows13
  HumaDutArbRows14
  HumaDutArbRows15
  HumaDutArbRows16
  HumaDutArbRows17
  HumaDutArbRows18
  HumaDutArbRows19
  HumaDutArbRows20
  HumaDutArbRows21
  HumaDutArbRows22
  HumaDutArbRows23
  HumaDutArbRows24
  HumaDutArbRows25
  HumaDutArbRows26
  HumaDutArbRows27
  HumaDutArbRows28
  HumaDutArbRows29
  HumaDutArbRows30
  HumaDutArbRows31.
Module ArbTable.
Definition verified i := exists r ps, nth_error PrfUpdate.rows i = Some r /\ wiring (Z.of_nat i) r ps.
Lemma certify i ps :
  (exists r, nth_error PrfUpdate.rows i = Some r /\ wiring (Z.of_nat i) r ps) -> verified i.
Proof. intros (r & Q & T). exists r,ps. split;assumption. Qed.
Lemma all_rows i : (i < 128)%nat -> verified i.
Proof.
  destruct i as [|i];[intros;exact (certify 0 ArbRows00.lines0 ArbRows00.cert0)|].
  destruct i as [|i];[intros;exact (certify 1 ArbRows00.lines1 ArbRows00.cert1)|].
  destruct i as [|i];[intros;exact (certify 2 ArbRows00.lines2 ArbRows00.cert2)|].
  destruct i as [|i];[intros;exact (certify 3 ArbRows00.lines3 ArbRows00.cert3)|].
  destruct i as [|i];[intros;exact (certify 4 ArbRows01.lines4 ArbRows01.cert4)|].
  destruct i as [|i];[intros;exact (certify 5 ArbRows01.lines5 ArbRows01.cert5)|].
  destruct i as [|i];[intros;exact (certify 6 ArbRows01.lines6 ArbRows01.cert6)|].
  destruct i as [|i];[intros;exact (certify 7 ArbRows01.lines7 ArbRows01.cert7)|].
  destruct i as [|i];[intros;exact (certify 8 ArbRows02.lines8 ArbRows02.cert8)|].
  destruct i as [|i];[intros;exact (certify 9 ArbRows02.lines9 ArbRows02.cert9)|].
  destruct i as [|i];[intros;exact (certify 10 ArbRows02.lines10 ArbRows02.cert10)|].
  destruct i as [|i];[intros;exact (certify 11 ArbRows02.lines11 ArbRows02.cert11)|].
  destruct i as [|i];[intros;exact (certify 12 ArbRows03.lines12 ArbRows03.cert12)|].
  destruct i as [|i];[intros;exact (certify 13 ArbRows03.lines13 ArbRows03.cert13)|].
  destruct i as [|i];[intros;exact (certify 14 ArbRows03.lines14 ArbRows03.cert14)|].
  destruct i as [|i];[intros;exact (certify 15 ArbRows03.lines15 ArbRows03.cert15)|].
  destruct i as [|i];[intros;exact (certify 16 ArbRows04.lines16 ArbRows04.cert16)|].
  destruct i as [|i];[intros;exact (certify 17 ArbRows04.lines17 ArbRows04.cert17)|].
  destruct i as [|i];[intros;exact (certify 18 ArbRows04.lines18 ArbRows04.cert18)|].
  destruct i as [|i];[intros;exact (certify 19 ArbRows04.lines19 ArbRows04.cert19)|].
  destruct i as [|i];[intros;exact (certify 20 ArbRows05.lines20 ArbRows05.cert20)|].
  destruct i as [|i];[intros;exact (certify 21 ArbRows05.lines21 ArbRows05.cert21)|].
  destruct i as [|i];[intros;exact (certify 22 ArbRows05.lines22 ArbRows05.cert22)|].
  destruct i as [|i];[intros;exact (certify 23 ArbRows05.lines23 ArbRows05.cert23)|].
  destruct i as [|i];[intros;exact (certify 24 ArbRows06.lines24 ArbRows06.cert24)|].
  destruct i as [|i];[intros;exact (certify 25 ArbRows06.lines25 ArbRows06.cert25)|].
  destruct i as [|i];[intros;exact (certify 26 ArbRows06.lines26 ArbRows06.cert26)|].
  destruct i as [|i];[intros;exact (certify 27 ArbRows06.lines27 ArbRows06.cert27)|].
  destruct i as [|i];[intros;exact (certify 28 ArbRows07.lines28 ArbRows07.cert28)|].
  destruct i as [|i];[intros;exact (certify 29 ArbRows07.lines29 ArbRows07.cert29)|].
  destruct i as [|i];[intros;exact (certify 30 ArbRows07.lines30 ArbRows07.cert30)|].
  destruct i as [|i];[intros;exact (certify 31 ArbRows07.lines31 ArbRows07.cert31)|].
  destruct i as [|i];[intros;exact (certify 32 ArbRows08.lines32 ArbRows08.cert32)|].
  destruct i as [|i];[intros;exact (certify 33 ArbRows08.lines33 ArbRows08.cert33)|].
  destruct i as [|i];[intros;exact (certify 34 ArbRows08.lines34 ArbRows08.cert34)|].
  destruct i as [|i];[intros;exact (certify 35 ArbRows08.lines35 ArbRows08.cert35)|].
  destruct i as [|i];[intros;exact (certify 36 ArbRows09.lines36 ArbRows09.cert36)|].
  destruct i as [|i];[intros;exact (certify 37 ArbRows09.lines37 ArbRows09.cert37)|].
  destruct i as [|i];[intros;exact (certify 38 ArbRows09.lines38 ArbRows09.cert38)|].
  destruct i as [|i];[intros;exact (certify 39 ArbRows09.lines39 ArbRows09.cert39)|].
  destruct i as [|i];[intros;exact (certify 40 ArbRows10.lines40 ArbRows10.cert40)|].
  destruct i as [|i];[intros;exact (certify 41 ArbRows10.lines41 ArbRows10.cert41)|].
  destruct i as [|i];[intros;exact (certify 42 ArbRows10.lines42 ArbRows10.cert42)|].
  destruct i as [|i];[intros;exact (certify 43 ArbRows10.lines43 ArbRows10.cert43)|].
  destruct i as [|i];[intros;exact (certify 44 ArbRows11.lines44 ArbRows11.cert44)|].
  destruct i as [|i];[intros;exact (certify 45 ArbRows11.lines45 ArbRows11.cert45)|].
  destruct i as [|i];[intros;exact (certify 46 ArbRows11.lines46 ArbRows11.cert46)|].
  destruct i as [|i];[intros;exact (certify 47 ArbRows11.lines47 ArbRows11.cert47)|].
  destruct i as [|i];[intros;exact (certify 48 ArbRows12.lines48 ArbRows12.cert48)|].
  destruct i as [|i];[intros;exact (certify 49 ArbRows12.lines49 ArbRows12.cert49)|].
  destruct i as [|i];[intros;exact (certify 50 ArbRows12.lines50 ArbRows12.cert50)|].
  destruct i as [|i];[intros;exact (certify 51 ArbRows12.lines51 ArbRows12.cert51)|].
  destruct i as [|i];[intros;exact (certify 52 ArbRows13.lines52 ArbRows13.cert52)|].
  destruct i as [|i];[intros;exact (certify 53 ArbRows13.lines53 ArbRows13.cert53)|].
  destruct i as [|i];[intros;exact (certify 54 ArbRows13.lines54 ArbRows13.cert54)|].
  destruct i as [|i];[intros;exact (certify 55 ArbRows13.lines55 ArbRows13.cert55)|].
  destruct i as [|i];[intros;exact (certify 56 ArbRows14.lines56 ArbRows14.cert56)|].
  destruct i as [|i];[intros;exact (certify 57 ArbRows14.lines57 ArbRows14.cert57)|].
  destruct i as [|i];[intros;exact (certify 58 ArbRows14.lines58 ArbRows14.cert58)|].
  destruct i as [|i];[intros;exact (certify 59 ArbRows14.lines59 ArbRows14.cert59)|].
  destruct i as [|i];[intros;exact (certify 60 ArbRows15.lines60 ArbRows15.cert60)|].
  destruct i as [|i];[intros;exact (certify 61 ArbRows15.lines61 ArbRows15.cert61)|].
  destruct i as [|i];[intros;exact (certify 62 ArbRows15.lines62 ArbRows15.cert62)|].
  destruct i as [|i];[intros;exact (certify 63 ArbRows15.lines63 ArbRows15.cert63)|].
  destruct i as [|i];[intros;exact (certify 64 ArbRows16.lines64 ArbRows16.cert64)|].
  destruct i as [|i];[intros;exact (certify 65 ArbRows16.lines65 ArbRows16.cert65)|].
  destruct i as [|i];[intros;exact (certify 66 ArbRows16.lines66 ArbRows16.cert66)|].
  destruct i as [|i];[intros;exact (certify 67 ArbRows16.lines67 ArbRows16.cert67)|].
  destruct i as [|i];[intros;exact (certify 68 ArbRows17.lines68 ArbRows17.cert68)|].
  destruct i as [|i];[intros;exact (certify 69 ArbRows17.lines69 ArbRows17.cert69)|].
  destruct i as [|i];[intros;exact (certify 70 ArbRows17.lines70 ArbRows17.cert70)|].
  destruct i as [|i];[intros;exact (certify 71 ArbRows17.lines71 ArbRows17.cert71)|].
  destruct i as [|i];[intros;exact (certify 72 ArbRows18.lines72 ArbRows18.cert72)|].
  destruct i as [|i];[intros;exact (certify 73 ArbRows18.lines73 ArbRows18.cert73)|].
  destruct i as [|i];[intros;exact (certify 74 ArbRows18.lines74 ArbRows18.cert74)|].
  destruct i as [|i];[intros;exact (certify 75 ArbRows18.lines75 ArbRows18.cert75)|].
  destruct i as [|i];[intros;exact (certify 76 ArbRows19.lines76 ArbRows19.cert76)|].
  destruct i as [|i];[intros;exact (certify 77 ArbRows19.lines77 ArbRows19.cert77)|].
  destruct i as [|i];[intros;exact (certify 78 ArbRows19.lines78 ArbRows19.cert78)|].
  destruct i as [|i];[intros;exact (certify 79 ArbRows19.lines79 ArbRows19.cert79)|].
  destruct i as [|i];[intros;exact (certify 80 ArbRows20.lines80 ArbRows20.cert80)|].
  destruct i as [|i];[intros;exact (certify 81 ArbRows20.lines81 ArbRows20.cert81)|].
  destruct i as [|i];[intros;exact (certify 82 ArbRows20.lines82 ArbRows20.cert82)|].
  destruct i as [|i];[intros;exact (certify 83 ArbRows20.lines83 ArbRows20.cert83)|].
  destruct i as [|i];[intros;exact (certify 84 ArbRows21.lines84 ArbRows21.cert84)|].
  destruct i as [|i];[intros;exact (certify 85 ArbRows21.lines85 ArbRows21.cert85)|].
  destruct i as [|i];[intros;exact (certify 86 ArbRows21.lines86 ArbRows21.cert86)|].
  destruct i as [|i];[intros;exact (certify 87 ArbRows21.lines87 ArbRows21.cert87)|].
  destruct i as [|i];[intros;exact (certify 88 ArbRows22.lines88 ArbRows22.cert88)|].
  destruct i as [|i];[intros;exact (certify 89 ArbRows22.lines89 ArbRows22.cert89)|].
  destruct i as [|i];[intros;exact (certify 90 ArbRows22.lines90 ArbRows22.cert90)|].
  destruct i as [|i];[intros;exact (certify 91 ArbRows22.lines91 ArbRows22.cert91)|].
  destruct i as [|i];[intros;exact (certify 92 ArbRows23.lines92 ArbRows23.cert92)|].
  destruct i as [|i];[intros;exact (certify 93 ArbRows23.lines93 ArbRows23.cert93)|].
  destruct i as [|i];[intros;exact (certify 94 ArbRows23.lines94 ArbRows23.cert94)|].
  destruct i as [|i];[intros;exact (certify 95 ArbRows23.lines95 ArbRows23.cert95)|].
  destruct i as [|i];[intros;exact (certify 96 ArbRows24.lines96 ArbRows24.cert96)|].
  destruct i as [|i];[intros;exact (certify 97 ArbRows24.lines97 ArbRows24.cert97)|].
  destruct i as [|i];[intros;exact (certify 98 ArbRows24.lines98 ArbRows24.cert98)|].
  destruct i as [|i];[intros;exact (certify 99 ArbRows24.lines99 ArbRows24.cert99)|].
  destruct i as [|i];[intros;exact (certify 100 ArbRows25.lines100 ArbRows25.cert100)|].
  destruct i as [|i];[intros;exact (certify 101 ArbRows25.lines101 ArbRows25.cert101)|].
  destruct i as [|i];[intros;exact (certify 102 ArbRows25.lines102 ArbRows25.cert102)|].
  destruct i as [|i];[intros;exact (certify 103 ArbRows25.lines103 ArbRows25.cert103)|].
  destruct i as [|i];[intros;exact (certify 104 ArbRows26.lines104 ArbRows26.cert104)|].
  destruct i as [|i];[intros;exact (certify 105 ArbRows26.lines105 ArbRows26.cert105)|].
  destruct i as [|i];[intros;exact (certify 106 ArbRows26.lines106 ArbRows26.cert106)|].
  destruct i as [|i];[intros;exact (certify 107 ArbRows26.lines107 ArbRows26.cert107)|].
  destruct i as [|i];[intros;exact (certify 108 ArbRows27.lines108 ArbRows27.cert108)|].
  destruct i as [|i];[intros;exact (certify 109 ArbRows27.lines109 ArbRows27.cert109)|].
  destruct i as [|i];[intros;exact (certify 110 ArbRows27.lines110 ArbRows27.cert110)|].
  destruct i as [|i];[intros;exact (certify 111 ArbRows27.lines111 ArbRows27.cert111)|].
  destruct i as [|i];[intros;exact (certify 112 ArbRows28.lines112 ArbRows28.cert112)|].
  destruct i as [|i];[intros;exact (certify 113 ArbRows28.lines113 ArbRows28.cert113)|].
  destruct i as [|i];[intros;exact (certify 114 ArbRows28.lines114 ArbRows28.cert114)|].
  destruct i as [|i];[intros;exact (certify 115 ArbRows28.lines115 ArbRows28.cert115)|].
  destruct i as [|i];[intros;exact (certify 116 ArbRows29.lines116 ArbRows29.cert116)|].
  destruct i as [|i];[intros;exact (certify 117 ArbRows29.lines117 ArbRows29.cert117)|].
  destruct i as [|i];[intros;exact (certify 118 ArbRows29.lines118 ArbRows29.cert118)|].
  destruct i as [|i];[intros;exact (certify 119 ArbRows29.lines119 ArbRows29.cert119)|].
  destruct i as [|i];[intros;exact (certify 120 ArbRows30.lines120 ArbRows30.cert120)|].
  destruct i as [|i];[intros;exact (certify 121 ArbRows30.lines121 ArbRows30.cert121)|].
  destruct i as [|i];[intros;exact (certify 122 ArbRows30.lines122 ArbRows30.cert122)|].
  destruct i as [|i];[intros;exact (certify 123 ArbRows30.lines123 ArbRows30.cert123)|].
  destruct i as [|i];[intros;exact (certify 124 ArbRows31.lines124 ArbRows31.cert124)|].
  destruct i as [|i];[intros;exact (certify 125 ArbRows31.lines125 ArbRows31.cert125)|].
  destruct i as [|i];[intros;exact (certify 126 ArbRows31.lines126 ArbRows31.cert126)|].
  destruct i as [|i];[intros;exact (certify 127 ArbRows31.lines127 ArbRows31.cert127)|].
  lia.
Qed.
Lemma circuit a r : 0<=a<128 -> nth_error PrfUpdate.rows (Z.to_nat a) = Some r ->
  exists ps, wiring a r ps.
Proof.
  intros A T. destruct (all_rows (Z.to_nat a) ltac:(lia)) as (q & ps & E & W).
  rewrite T in E. injection E as <-. rewrite Z2Nat.id in W by lia. now exists ps.
Qed.
End ArbTable.
