import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,72,32⟩
def factors := Factors.ofNum 4573 6765 4959

private def p32 : Recipe := ⟨0,65537,0xd10994ee0cc78ea00cfa8ee49ae0c17600d30994ee0cc78ea00d1a8ee49ae0c17600d50994ee0cc78ea00d3a8ee49ae0c17600d70994ee0cc78ea00d5a8ee49ae0c17600d90994ee0cc78ea00d7a8ee49ae0c17600db0994ee0cc78ea00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨100,65538,0xd75859a4298057500d7594a3a2ef7ec400d759e83cbf74c7900d796382c227898300d79dbafbdd0101900d7a20293585ca4100d73b74d46ce2db400d7780bc5daac2a400d798ee5ad056f2b00d9b28c55be26b6400d5a432e069f372c00db1ad1165144e4d00d710dcaa2abeb9600db6a939e2758f6600d75a53e3724d18600dbc49595e21ddd100d7a4b9cc7d8445f00dd07fbddfbfa96900d7ad0e98cf4425d00dbc6c03ba4699ef00d3007ae803ba76f00d7563e3b9decaa200d7572ed1a3643f200d757ccd433e11a700d7938ed457ebbb100d79b11a4127424700d79f593b8dcfc6e00d7383d5b864431000d774d44cf40d80000d795b6e1e9b848400d787f0c0eac607300d5a1ba4c6b83cf000d7fe6d4a4795ada00d70f3c612f554b700d94757de916eed300d758387ae6b96b300d99899180fdfae800d7a21074b2f768d00d9d9d7d3197ce3d00d7a9d71fe8a57b800d97d2372c15245e00d1e45fe09ed7c12⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨152,65538,0xd78c9f37ca365c300d78eb3ccbcd9c580000000000000000000d74983a933a8fc300d752e899f92029d0000000000000000000d3de1af543e3e4000d53c1b0f0974fc800dbaf5645c766ec900d788dab1fa1cea000dbc5fba309ac43e00d79a1ef1a5a366200dbc8cc76e204e5100d7901fa6c7aa11e00dba814e8104811d00d758f04ebb67de000db3e9ba881c944700d57219f8fbcdfc500d7566ece44f9ed900cfc91079e86894e0000000000000000000d7864036a29fbde00d78851ad42de6600000000000000000000d741d954c53e45300d74b309da1d0a2a0000000000000000000d3b6f4f7736db1800d528093dc48094800d98a0b932c04bbe00d783e2d2f64bdeb00d99f6e0d7431a7e00d794887307434b300d9a2c2da3ac773900d789bb67698085400d985c35a6b0d1cd00d7512fa803148aa00d9246822621b0e900d55dba8a07c74f600d52d8f0b75165b000cf171878a7ed26f⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨121,70352,0xd70cc5d3d692a75000000000000000000000000000000000000d56604e8b7f3f39000000000000000000000000000000000000d1e9770a26362ab00dbac6b42944b05200d7753bc558dc48000db86772febf4a9500d74effcb408e44000db4bef950291a6400d70e8aa30bb3a5f00d9f9e94e8c902a500d571c5f256c56c200d92ccfb0490dee400d336bb9cb7432de00d514bf3d7f318bb00cbf54aa68d066e6000000000000000000000000000000000000d700b554bd2fc5e000000000000000000000000000000000000d54bb73addd2fbd000000000000000000000000000000000000d184da202b3553c00d98ae157efef2e500d76af9933bafafb00d968f866b26842f00d743e4cd53a380600d933aa14d89addf00d70273681adb07c00d7d68c7b3f202ef00d5574173471c1e000d717a1b43e073b900d3024d4d26a1ad000d1ea3921b896b7f00cb41477c5c7af4b⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨236,77133,0xd901adc8c6c4d3100d5b9e825df4a3ce00d7aed20a0a68e8900d563b754ddb47a800d74b46bfaac329100d3f203be3f2f35000d5c3ad0b2951dd800d31a7e253928abc00d3d0b8ef317b53d00cf4e2196e9356cf00cf2c104d849150100c77bdf480376315⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨464,82039,0xd186c0f4cfc3e9000d18f90abe0b5de700d1955a291a530f900cf559312c4d3a3e00cf7d854ef97be7200cf944813e9b4e8b00c92d0d608c1fabc00cb5518e420f1f1600cbbc87a85c5ea6000d903a35a12233de00d3aae0e29a4119e00d78fa01397b0f4500d3403ed2b44eda200d714ec96c1f49a500d1994b7d3c4168000d548ec296daefaf00cfa2b989611ba4200d31497f17a54f3800cbfbd4e2160e7f200cbd95ce0175e44e00c382aed1780629200d18544415f0b82500d18e13f86ffd77c00d193dd75a99aa8e00cf53dbd45b0945d00cf7bce108fb189300cf9290d57fea8aa00c927953bc1e1cdf00cb525cd1bbd302700cbb9cb95f73fb7100d5e3cf9d9fdc41c00d3a9737250104a400d5760a45f03f02200d33f29642cbeb7e00d5041bbc1a8fabf00d197cec9cb8901500d336cdb4822a2ad00cfa1024af75146200d1075b48f608abc00cbf918cfb0ef90400c9a84df4ff7935e00c37b7d927df1c0c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨506,85347,0xcf2d0c6d16a559e00cf333f5189e3f640000000000000000000cd05e180cc372c900cd20e5836be57570000000000000000000c70b5120919b2f200c7ecc629dd4d35100d5b5f4e045269e900d1629429157d51500d543fa09a241c3100cffeb31f52530a900d3aea0d2984ed3c00cf378b58a76f4a000d1edeadf35fed9000cd32c58dd10630000cf97f38e01b00fb00c950e32783de3ab00c916fc7414f92d200bff05cc2afde8940000000000000000000cf2a3e14fa7fd0300cf306c928eb906f0000000000000000000cd0241bc8330acc00cd1d3423b1dd6670000000000000000000c5fa7f7ca4b6dbc00c7dddd254e42e4200d3992bd6e3338dc00d16005d8adea51300d3301e5962d9e1700cffabf3a39e9fa900d1957d531fce12500cf34b599f17128700cfd3712d6f7b12b00cd2f0901d440c4e00cd8412ab17ee86500c9492ca91940d0e00c5ffb3acfc50edb00bfa59b4a6b2f2f4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨529,87293,0xcbbf02c8c11fa3f000000000000000000000000000000000000c98870decc1acfa000000000000000000000000000000000000c3e269604798f9a00d353f7964934c9400cf10e13323986ac00d1ebd28b35ddbb500cd7fe71c4849e2200d13e6273d71786700cbc6375e82d1ff200cf6167d006c73f500c9a928d51eefd3500cd13afb0435abee00c5899735a9ca99f00c5680303dcc498800bd1c66f401ed7c9000000000000000000000000000000000000cbb6eb79258896d000000000000000000000000000000000000c97dccb7c36e92b000000000000000000000000000000000000c3b9b5b6aa8cc0800d13e1c4c85bb05b00cf0d5c5dcbc557e00cfce72b5ac3801600cd7a563eb89265900cf2c507bba370b800cbbe12fe00fc91e00cd4f1fb2017edd700c99e48d724b27f900cb06f219c18a8fa00c5737048cbc51ba00c34c0220baf16e000bbd215583a863da⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨423,88943,0xcdd3e874c039a2900cb856d3d94fd69b00cd4d7b0d445281000cb0aef881d3074200cba507b7a2801e300c92e4fdde9b317d00c9c17295f653b9000c70357d7cd6b20e00c7443464727960c00c1724b19e5caa3100bfa2b7a5d9464ed00b7e8b166e6d52f7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨372,90888,0xc56a037ef9dc4cd00c574b616ce054b100c57bbcb7fbd637e00c1ecdb747d0b7a400c31b19f25b2587000c32fff39d5899f800bb509037cded42d00bd76203fdba921100bde8c0be884e0c500cd51651bed647c100c90a5f89a02282300cbd10542f2c703000c762a85acbe45b000cb1858f5eb2aed800c580861cecef7e900c91706fb18e5bfa00c33d41afca9ef1e00c565a23ce34c84300bf1773e8df8108600bd97d7765d5787100b5641e07ca1086600c573d7a74e75fb200c57e8a3f229ef9700c58590e0506fe6100c1ff625f286cc0200c3245d67b0d629f00c33942af2b3a4268ebb87d1b496bebd500bd8a9a758354c6700bdfd3af42ff9b1900cf74f03ab68ea9d00c9108c33657684900cf0101246c2535200c76af852dcc0f4000cd35e19513491b300c58a5a4541892ce00cb346bff5cad33b00c3468525204f94c00c78b4f2c3d5e7bb00bf21b103b356db000bfc2ce711d7cd7900b587703e1c9df20⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨722,92317,0xc1cf5743c0abc0200c1dbcb1f09a6bbb0000000000000000000bf4d9327dde672c00bf79cb6a9f3b5e30000000000000000000b9305983b915ef600bb12d086850774d00c9b63e176e2d18600c557ce03d6a08b100c929b9884fa053b00c3c35c1f6fada5d00c763376db712dcc00c1e474d9cddae8800c564ed4c97f082300bf9732e9b6e1b9c00c1ef719301281de00bb76be387cf6e4f00bb22dab715e782900b1d9bc2fb6f36d70000000000000000000c1eaf99538b619600c1f7a7a01c93cba0000000000000000000bf69503d6825faf00bf96469f20303c90000000000000000000b97d7cde55d8f3900bb3a47539feec2200cbe468f1f61068c00c5689270250ee7d00cb4916cbe3c3bf700c3da74fecd0c6f700c988a32c8df421600c3003c7f93b5f1a00c78a872c419220600bfb426c3110110700c511d188fad7a7f00bba0231fa45097500bd417eb18f7e3e100b335e2b19362c2b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨782,92609,0xbf2fd5660b46787000000000000000000000000000000000000bbd95e2eefe2da3000000000000000000000000000000000000b7112cee438345400c7173fa06874e7400c1b59151083649c00c57aec49b275f2b00c11f3b507501a7d00c3c57d05767880a00bf35f4f5b52151700c1cc34c0283299f00bd050af0d5cc4ac00bf44241d7528d0f00b7b83bbdc62984800b77a8b6439e278600af196e79501af14000000000000000000000000000000000000bf4e71678b5042c000000000000000000000000000000000000bd0ccc1c8e042a5000000000000000000000000000000000000b76871dc848ceb200c934aa9c5675f8200c1d8bb52383930300c7a2d75e15facf800c138084f8865f5800c5f5430921cb82800bf54d440061c71800c3fcafeec66eae900bd2620d644b100000c16649cb6f9875b00b90be43b683ad8800b9a26c4370db8be00af92df6048deb48⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨839,92594,0xc589856ec19b1f000bf38b7e4263afe400c50aeb2a2b1540100bd9e592d52dcdaf00c33e9982243204b00bbc586b2fa3f00500c13f5e7707825c500b9805ae380f41d600bdaf4f0ce3f0fb100b53f170dee4a04c00b5ef36679720f9100abdebec320e4073⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨518,101373,0xb9751b71c67493400b980462470dd63d00b9879ba7434d46700b5e5115e07699bb00b714682b86b241c00b727b5108d577e100af794fe098352b300b1732002938ac2300b1e16797da9b13000c1f92dcfed9405700bd4ffad24b78ba600c13934c4abbc65400bb92e3428997eaa00bf55a40fc70b63800b98c9ac9ff9aaf200bd39ba0c97a4fca00b733f461146ef9a00b98820a55b3d90600b31272c74bfbb2200b1d09cbd48af41b00a96e6c5fd9da330⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨321,101015,0xb5ebe51f300ca9400b5f8c8787cd88eb0000000000000000000b354335c47e25f500b37e3d92b6a32670000000000000000000ad36a5eb33c5da000af0e1e313896d8a00bf44ae166a85cb700b9ab1b8304630f300bd94556c6cc28f800b901898fbf08c1f00bbbd8f05198cc6d00b700e015d545bfa00b9a3a05a03c97f400b39a28af5abe27500b7183e586c871a700af6f4fa42c4375400af454d59740ff4c00a5d443a09decd48⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨377,100635,0xb34d87b7fe478c6000000000000000000000000000000000000afec39d9250e21b000000000000000000000000000000000000ab10602a58370c200bbaa1836100377b00b716854884b495a00bb0a982ab6664cb00b551e0d47887e1d00b92803e6ef1099100b353f701f0d63c800b718dd37dc7296d00b10ddb9815475cc00b375d32462964e300abaf2cc4d09739900aba4de566e1802300a3143d38882f251⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,100804,0xb91d56255c68f0300b371646e23919c300b763f563adaeb8e00b1be53f67e637a600b58845737ebd0cf00afbbd7ed31f719f00b36c57d864bd41000ad50aeb67bc647a00afca29b69f2326700a7cdddd2248a27800a7f810c3da137f4009f287b2a08c0bb5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨325,101990,0xad08d0412b3f2a400ad10aa9b220372800ad15d2f2824b39800a94ab7f0da0a32800a97a53d7df355e000a995745801867d58ea1d4d2dff809cc000a3da08610302a6900a53480dde896baa00b57ee0e0cf26a2800afe802664d40e2700b3d6bec20e626f900af21debb21b251d00b1fb561988db36700ad19567caba61a500afc74d227738f0200a9a6ab13253ca5900ad0e9fbcf0e8a6b00a56041089f44c3800a5303ba81ae856b009bbfc2cd3d8c7b8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,102964,0xa9593b3ba3e3f9400a96259d9b393a8e0000000000000000000a5c9a75c7be39dd00a701f69413d0f9800000000000000000009f917a7f4edc31700a15d1a322fe70e100b1f406f0b51261c00ad3af0861d22b2f00b130fda49e32c8000ab73a04edb4364e00af47fb4e8ad047d00a968b213e44551000ad2b47ce359b3a900a715530fe9d4b6900a97ee7246d5466300a1da706dcd6fb4d00a1b00484b75f88000992c7deb72a5fa9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨351,103126,0xa5cf33f0ffb7851000000000000000000000000000000000000a349f8488e596010000000000000000000000000000000000009d65ce7ccbfe8ed00af4758423110e8600a9992807787c5b500ad8f5d34f2c28d100a7e383f2372ec6600abaf457d458ecbd00a5d843c16cd68e000a98cc64d420bece00a36a8787ac3f90100a5fee2b770c2162009f19856b4949404009f1dc6c9c938ecd009569d3f28a2bd51⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨418,103373,0xabb2ad006dc9a5600a70d1a8a0bb812100ab0852870eb832300a53cdb7ff4e876100a91bb3b83a5114000a332a8caa4a794000a70092f98a83b72009fc4e403ff8db1000a33afe36fa54d41009b32b59b2fc5797009b5c3d8ea3ff4bc00918ed8172e8f705⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,104434,0x9f6ead28864e4cf009f79872226740fa009f80a7a0c3d5078009bc22b69208a1ed009d011b0651a102a009d1359bed3bc6a58e9543973a831461a0097407de9210737d00979f6f97768a3ba00a921e4528e629c400a361dfebf60db6800a75c2779638b78600a19aa05d722b5d300a56e9a72f056b69009f8582a4d8bc0b700a341f2d4fdbf454009d1eed9e082f736009f78c5f934a44bc0097d98adee69b3bc0097b13a8ddce8495008f349edc566660b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,105205,0x9be157b71e218c3009bedf632f41d78d0000000000000000000993b01864eb3c5e009962694ffbde90b00000000000000000009318efe122bab170093dfb440a75fa2500a57a142ebc3a04f009fc8dcf45c3996d00a3c39d46f7f75a0009f07fed1d0e003400a1dc03e66e1de3f009bf6bda13617788009faaa0097246d3900997c9714b9815a4009d0d71a21351f960095439f1663d4ab3009537867f47bd613008ba4fb61ece5fd9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,105173,0x9945e264eccfb5100000000000000000000000000000000000095cb4c3993827030000000000000000000000000000000000008ff9a237d0d5d1c00a1f0a51703f114a009d2a23c8fef7c8300a1293aee2a14af6009b59c9a511f73a1009f3b52e5c21d57800994c2eb98fa0556009d1da071437e0b50095f79d3cf15ba5400996c099ff68075d0091876db4952ef5a0091a21ac1e9052b30089019b3bef16c97⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105274,0x9f4bc4c011ae06100998b0b991581739009d8c73048c0a0ae0097c93b7be3146ab009ba2be62be10f070095b41785ff08f41009975a8e3043a0dd00933eff20d96bd220095c7ac1b1038030008db48263da4f3d7008f01efb06d266c300850c215a9e0c9c0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105914,0x930a54456781629009311b74a41ac5dc009316a542d3f7904008f4b7f512556725008f7701354af0dac008f8f99b0302921e0087daf44044ed1160089e8f9e5e61adb8008b337da561d5b2d009bb7bbab93969d40097052bf03864193009b048e47ddb9e6100952b2d3ce48a67300990f889d147d4b4009319e8fa4e439070095d9a85e9abc7cc008f9f0eb84634fd80093168d9d31dfdf1008b5b7332ae3a1f7008b32ccaec5c8aa500819d4f6bb6a4234⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106110,0x8f50e4e7bd73296008f59b5d8a8614eb00000000000000000008bb4889a3c49a27008beb765ecf1ddd800000000000000000008537e60cbd1d75a00873939422dd4f1200991287640a64cf10093454e04cb25837009744a5efc05db4a0091744b3d45251a000955333e156c4466008f5fbee7515bad100932d5bfd178abba008d07affb3ab8439008f775fca7fc19570087aeb82b1ba962b0087277e7b571d9ca0079f93b26a21d585⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105955,0x8b9d1d2cb2da9e80000000000000000000000000000000000008914376d500a80e0000000000000000000000000000000000008162ec5ee6bba1a009549739c53751b2008f8627474656d8600938629b6f86f801008dbf5f567566bdd00919801d10df400b008ba5a5c77fb6e38008f68f6c4771e272008932b58bb71b3e1008baf8b7856811d50083847c03d4592f2007f7ee7f2101700f00738e8180e05a8af⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106488,0x91881250f23dc51008bcf4e663f81bd3008fcc134afe2a1f9008b066ef7275388b008dd6ff2f48dae890087dedcb41e0a63e008b8bbf951888cae00853967cb8ba688c0087986c44b587fb9007da3a55e27bb39600778b3e236e2238100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108686,0x83bcd4fd7a7de680083d2f8f263f3e5b0083df82298c88f2b007f7fd999ee3b748007feaa1ab2031a7a00810f99dd09d8d2f007503441b2671a5c00793d0b1d8c3bc770079b206242aa168d008dbf42a4471c2a300890605bad1de945008bfe77473e3b77200871ed4df733d8a70089f017ef06421960083e80cdb4b0568100877a547104a7ade00812034f09ddd0cc0083341b2380adf530079f72ea184077620000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111587,0x7fb4fe14ad33ea1007fc901a3af373ad00000000000000000007b72563597ecc7b007bda248202a670000000000000000000006f8694917e7c7a6007546ecde76555b30089d752534b1a1fb00851110681d6560d0089054c2ae6ce01f008321758693e41760085ea1105ff1d800007fd64ad22a6322300836c529b95a4058007d0d121f7c40bdf007f409e29a11c5fe0077036ecfc15c43b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113582,0x7bae18585530bfb000000000000000000000000000000000000778dde38092f67a0000000000000000000000000000000000006b92c116814dbac0085d4baade414c1e00810d8344bf597510083fe996030f98df007f1873c3f56caa40081d6119cea6bfb7007bbdd1af60ed498007f59c03ea2cbbc20077eca02f760d8d1007b37a535a41ab84007186d4e74c2686a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114924,0x81c2275839bef78007d01865bb4cf6b2007fe3f17427929a1007b080027009ad1a007db4bb7a763d3140077978fafeb945b7007b350694197c6b800739090d393f29b90075f3f6c121bc9880067e17bc3fc264760000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 367308837072447667541307881457484316196242668937147949864729463

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
